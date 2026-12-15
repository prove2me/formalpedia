-- Prove2me | solution 1 for Q812AM3.slowTail_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T16:19:57.357473+00:00
-- url     : https://prove2.me/submissions/c83265d2-82bd-4eb3-a0e3-df2a05a3aa52

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000
import Theorems.hex_8b.hex_63.Thm_Arm64Ct_treach_done
import Theorems.hex_56.hex_57.Thm_Arm64Ct_treach_step
import Theorems.hex_87.hex_c1.Thm_Q772_Wrote_isRw_q837l
import Theorems.hex_7b.hex_70.Thm_Q772_Wrote_mono_q837l
import Theorems.hex_27.hex_4b.Thm_Q772_Wrote_trans_q837l
import Theorems.hex_de.hex_6f.Thm_Q772_Wrote_w64_q837l
import Theorems.hex_ae.hex_24.Thm_Q772_code_write64_q837l
import Theorems.hex_e6.hex_23.Thm_Q772_isRw_congr_q837l
import Theorems.hex_44.hex_b0.Thm_Q772_read64_congr_q837l
import Theorems.hex_a2.hex_b7.Thm_Q772_rwN_write64_q837l
import Theorems.hex_14.hex_de.Thm_Q812AM3_AC_hal_q837l
import Theorems.hex_77.hex_e3.Thm_Q812AM3_AC_hlt_q837l
import Theorems.hex_21.hex_61.Thm_Q812AM3_AC_mb_q837l
import Theorems.hex_2c.hex_3c.Thm_Q812AM3_AC_si_q837l
import Theorems.hex_02.hex_02.Thm_Q812AM3_AC_sp80_q837l
import Theorems.hex_98.hex_40.Thm_Q812AM3_AC_stk_q837l
import Theorems.hex_7a.hex_e0.Thm_Q812AM3_AC_w336Rw_q837l
import Theorems.hex_07.hex_3d.Thm_Q812AM3_AC_win336_q837l
import Theorems.hex_bc.hex_c7.Thm_Q812AM3_ctxB_img_q837l
import Theorems.hex_b4.hex_19.Thm_Q812AM3_ctxB_q837l
import Theorems.hex_7d.hex_5b.Thm_Q812AM3_ctx_image_q837l
import Theorems.hex_7b.hex_c1.Thm_Q812AM3_ctx_rw_q837l
import Theorems.hex_9b.hex_6e.Thm_Q812AM3_ctx_word_q837l
import Theorems.hex_43.hex_3f.Thm_Q812AM3_inRange_add_q837l
import Theorems.hex_7f.hex_b0.Thm_Q812AM3_thr64_q837l
import Theorems.hex_71.hex_63.Thm_Q812AM3_top_rw_q837l
import Theorems.hex_7d.hex_18.Thm_Q812AM3_u64_rwN_q837l
import Theorems.hex_c2.hex_6f.Thm_Q812AM3_u64_w64_q837l
import Theorems.hex_9c.hex_8e.Thm_Q812AM3_win50_set_q837l
import Theorems.hex_b0.hex_86.Thm_Q812CF4_sSt_q837l
import Theorems.hex_92.hex_e0.Thm_Q812Fr2_add_ofNat_add_q837l
import Theorems.hex_cb.hex_2f.Thm_Q812Fr2_len_leBytes32_q837l
import Theorems.hex_58.hex_95.Thm_Q812Fr2_len_leBytes64_q837l
import Theorems.hex_34.hex_e9.Thm_Q812Fr2_toNat_add_ofNat_q837l
import Theorems.hex_12.hex_fa.Thm_Q812L2_SV_cast_q837l
import Theorems.hex_cd.hex_b8.Thm_Q812L2_stJ_q837l
import Theorems.hex_4e.hex_52.Thm_Q812L2_stR_q837l
import Theorems.hex_67.hex_a1.Thm_Q812L2_x_addi_q837l

section
-- module Solutions.Q837L.Q772.Mem
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

theorem toNat_add_of (x : BitVec 64) (i : Nat) (h : x.toNat + i < 2 ^ 64) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

/-! ## `frame` and `bound` -/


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

theorem isRw_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : IsRw m x) :
    IsRw (m.write8 a v) x := by
  refine ⟨(perm_write8 m a x v).trans h.1, ?_⟩
  by_cases e : x = a
  · subst e
    unfold Mem.metaReadable Mem.write8
    simp only [if_true]
    rcases m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩ <;> rfl
  · have h2 := h.2
    unfold Mem.metaReadable at h2 ⊢
    unfold Mem.write8
    simp only [if_neg e]
    exact h2

/-- The permissions, VM metadata and bytes `x` of a write elsewhere. -/
theorem vmMeta_write8_ne (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : x ≠ a) :
    (m.write8 a v).vmMeta x = m.vmMeta x := by
  unfold Mem.vmMeta Mem.write8
  simp only [if_neg h]

theorem code_write8 {m : Memory} {a : BitVec 64} (v : BitVec 8) (h : Code m) (ha : IsRw m a) :
    Code (m.write8 a v) := by
  intro i hi
  have hi' := h i hi
  have ne : 0x1001000#64 + BitVec.ofNat 64 i ≠ a := by
    intro e
    rw [e, ha.1] at hi'
    exact absurd hi'.1 (by decide)
  rw [perm_write8, read8_write8, if_neg ne]
  exact hi'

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



theorem code_write32 {m : Memory} {a : BitVec 64} (v : BitVec 32) (h : Code m) (ha : RwN m a 4) :
    Code (m.write32 a v) := by
  unfold Mem.write32
  have k : ∀ i, i < 4 → IsRw m (a + BitVec.ofNat 64 i) := ha
  refine code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _ h ?_) ?_) ?_) ?_
  · exact k 0 (by omega)
  · exact isRw_write8 _ _ _ _ (k 1 (by omega))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 2 (by omega)))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 3 (by omega))))

end Q772
end

section
-- module Solutions.Q837L.Q772.Exec
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem clean_nil : Clean [] := fun _ h => (List.not_mem_nil h).elim

theorem clean_read (a : BitVec 64) (n : Nat) : Clean [.memRead a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_read2 (a b : BitVec 64) (n m : Nat) : Clean [.memRead a n, .memRead b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

theorem clean_write2 (a b : BitVec 64) (n m : Nat) : Clean [.memWrite a n, .memWrite b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

/-! ## Register-only and control-flow instructions -/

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

end Q772
end

section
-- module Solutions.Q837L.Q772.Wrote
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
open Arm64 ChachaPolyCt

namespace Q772

theorem Wrote.refl (A : BitVec 64 → Prop) (m : Memory) : Wrote A m m :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem Wrote.rwN {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    {n : Nat} (hx : RwN m x n) : RwN m' x n := fun i hi => h.isRw_q837l (hx i hi)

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
  w.trans_q837l (Wrote.w8 v (ha i hi) (w.isRw_q837l (h i hi)))

theorem Wrote.w32 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 32)
    (ha : InSet A a 4) (h : RwN m a 4) : Wrote A m (m.write32 a v) := by
  unfold Mem.write32
  exact ((((Wrote.refl A m).next ha h (i := 0) (by omega) _).next ha h (i := 1) (by omega) _).next
    ha h (i := 2) (by omega) _).next ha h (i := 3) (by omega) _


end Q772
end

section
-- module Solutions.Q837L.Q812.Frame2
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
open ChachaPolyCt Arm64 Mng

set_option linter.unusedVariables false

namespace Q812Fr2

/-! ## Generic list and arithmetic facts -/

theorem mul_succ_le {k i S : Nat} (h : k < i) : k * S + S ≤ i * S := by
  have := Nat.mul_le_mul_right S (show k + 1 ≤ i by omega)
  rw [Nat.succ_mul] at this; exact this

/-! ## Geometry of groups -/

theorem si_wf {st : MallocngState} (hsi : StateInv st) : ∀ g ∈ st.groups, GroupWf st g := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_parent {st : MallocngState} (hsi : StateInv st) :
    ∀ g ∈ st.groups, ∀ pid pidx, g.parentSlot = some (pid, pidx) →
    ∃ pg ∈ st.groups, pg.groupId = pid ∧
      ∃ (h : pidx < pg.slots.length) (preq off : Nat),
        pg.slots[pidx]'h = .nestedGroup g.groupId preq off := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_metaAreas {st : MallocngState} (hsi : StateInv st) :
    ∀ ma ∈ st.metaAreas, ma.base ≠ 0#64 ∧ ma.base.toNat % 4096 = 0 ∧
      PURE_MMAP_MIN_ADDR ≤ ma.base.toNat ∧ ma.base.toNat + 4096 ≤ PURE_USER_VA_LIMIT ∧
      ma.carvedSlots ≤ META_AREA_NSLOTS := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem sizeClassUnits_pos : ∀ sc, sc < 48 → 1 ≤ sizeClassUnits sc := by decide

theorem gfacts {st : MallocngState} {g : GroupDesc} (hwf : GroupWf st g) : GFacts g := by
  obtain ⟨_, _, _, _, _, _, _, _, h9, h10, _, h12, h13, _, _, _, h17, _, _, _, _, _, _, h24⟩ := hwf
  refine ⟨?_, h17, ?_, ?_, ?_, ?_⟩
  · unfold GroupDesc.stride groupStride
    rcases h9 with h9 | h9
    · simp only [h9, if_true]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        have := hc.2; omega
      · have := sizeClassUnits_pos _ h9
        unfold sizeClassStride UNIT; omega
    · have := (h10 h9).2.1
      simp only [h9, MMAP_SC]; simp
      omega
  · unfold fpLen; split
    · rename_i hp; have := (h12 hp).2.2.2.1; omega
    · rename_i hp; exact (h13 (by omega)).2.1
  · intro hp; unfold fpLen; simp only [hp, if_true]; exact (h12 hp).2.2.2.1
  · unfold fpLen; split
    · rename_i hp; have := (h12 hp).2.2.2.2; unfold PURE_USER_VA_LIMIT at this; omega
    · rename_i hp; have := (h13 (by omega)).2.2; unfold PURE_USER_VA_LIMIT at this; omega
  · intro k hk o r hs
    have := h24 k hk
    revert this hs
    cases g.slots[k] with
    | free _ => intro hs _; simp [slotInt] at hs
    | userAlloc aid req off =>
      intro hs h; simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; exact h.2.2.2.1
    | nestedGroup cid preq off =>
      intro hs h; simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; exact h.2.2.2.1


theorem wf_slot {st : MallocngState} {g : GroupDesc} (hwf : GroupWf st g) :
    ∀ (idx : Nat) (hidx : idx < g.slots.length),
    let bitSet := ((g.availMask ||| g.freedMask).getLsbD idx) || decide (g.activeIdx < idx)
    match g.slots[idx]'hidx with
    | .free _ => bitSet = true
    | .userAlloc aid req off =>
        bitSet = false ∧
        aid < st.nextAllocId ∧
        off ≤ 255 ∧
        16 * off + req + 4 ≤ g.stride ∧
        (MMAP_THRESHOLD ≤ req → g.sc = MMAP_SC) ∧
        (g.sc = MMAP_SC → (g.mapPages * 4096) - (16 + 16 * off + req + 4) < 4096)
    | .nestedGroup cgid preq off =>
        bitSet = false ∧
        g.sc < 48 ∧
        off ≤ 255 ∧
        16 * off + preq + 4 ≤ g.stride ∧
        ∃ cg ∈ st.groups,
          cg.groupId = cgid ∧
          cg.sc < g.sc ∧
          cg.mapPages = 0 ∧
          cg.parentSlot = some (g.groupId, idx) ∧
          cg.nestingDepth = g.nestingDepth + 1 ∧
          cg.groupAddr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) ∧
          preq = cg.nestedBytes := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h24⟩ := hwf
  exact h24

theorem isChild_of_slot {st : MallocngState} (hsi : StateInv st) {p : GroupDesc}
    (hp : p ∈ st.groups) {idx : Nat} (hidx : idx < p.slots.length) {cid preq off : Nat}
    (hs : p.slots[idx] = .nestedGroup cid preq off) : ∃ c, IsChild st p c ∧ c.groupId = cid := by
  have h := wf_slot (si_wf hsi p hp) idx hidx
  simp only [hs] at h
  obtain ⟨_, _, _, hb, cg, hcg, hid, _, hmp, _, hdep, haddr, hpreq⟩ := h
  subst hpreq; subst hid
  exact ⟨cg, ⟨hp, hcg, hmp, hdep, idx, hidx, off, hs, hb, haddr⟩, rfl⟩

theorem parent_of {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    (h0 : g.mapPages = 0) : ∃ p, IsChild st p g := by
  have hwf := si_wf hsi g hg
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h11, _⟩ := hwf
  cases hps : g.parentSlot with
  | none => have := h11.1 hps; omega
  | some ps =>
    obtain ⟨pid, pidx⟩ := ps
    obtain ⟨pg, hpg, _, hidx, preq, off, hs⟩ := si_parent hsi g hg pid pidx hps
    obtain ⟨c, hc, hcid⟩ := isChild_of_slot hsi hpg hidx hs
    have : c = g := nodup_map_inj (si_ids hsi) hc.2.1 hg hcid
    subst this; exact ⟨pg, hc⟩

theorem slotAddr_toNat {st : MallocngState} (hsi : StateInv st) {g : GroupDesc}
    (hg : g ∈ st.groups) {k : Nat} (hk : k < g.slots.length) (o : Nat) (ho : 16 * o + 4 ≤ g.stride) :
    (g.slotAddr k + BitVec.ofNat 64 (16 * o)).toNat = g.groupAddr.toNat + (16 + k * g.stride + 16 * o) := by
  have F := gfacts (si_wf hsi g hg)
  have := mul_succ_le (S := g.stride) (show k < g.lastIdx + 1 by have := F.len; omega)
  have := F.fp; have := F.bound
  unfold GroupDesc.slotAddr
  rw [add_ofNat_add_q837l, toNat_add_ofNat_q837l]
  omega

theorem slotInt_fp {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {k : Nat} (hk : k < g.slots.length) {o r : Nat} (hor : 16 * o + r + 4 ≤ g.stride)
    {a : BitVec 64} : InSlotInt g k o r a → InFp g a := by
  have F := gfacts (si_wf hsi g hg)
  have := mul_succ_le (S := g.stride) (show k < g.lastIdx + 1 by have := F.len; omega)
  have := F.fp
  unfold InSlotInt InFp InRange; omega

theorem child_geom {st : MallocngState} (hsi : StateInv st) {p c : GroupDesc} (hc : IsChild st p c) :
    ∃ idx, ∃ hidx : idx < p.slots.length, ∃ off,
      p.slots[idx] = .nestedGroup c.groupId c.nestedBytes off ∧
      16 * off + c.nestedBytes + 4 ≤ p.stride ∧
      ∀ a, InFp c a ↔ InSlotInt p idx off c.nestedBytes a := by
  obtain ⟨hp, _, hmp, _, idx, hidx, off, hs, hb, haddr⟩ := hc
  refine ⟨idx, hidx, off, hs, hb, fun a => ?_⟩
  have h1 := slotAddr_toNat hsi hp hidx off (by omega)
  rw [← haddr] at h1
  have : fpLen c = c.nestedBytes := by unfold fpLen; simp [hmp]
  unfold InFp InSlotInt InRange; rw [this, h1]

theorem fp_child {st : MallocngState} (hsi : StateInv st) {p c : GroupDesc} (hc : IsChild st p c)
    {a : BitVec 64} (ha : InFp c a) : InFp p a := by
  obtain ⟨idx, hidx, off, _, hb, hiff⟩ := child_geom hsi hc
  exact slotInt_fp hsi hc.1 hidx hb ((hiff a).1 ha)

theorem fp_top_eq {g : GroupDesc} (hp : 0 < g.mapPages) {a : BitVec 64} :
    InFp g a ↔ InRange g.groupAddr (g.mapPages * 4096) a := by
  unfold InFp fpLen; simp [hp]

theorem fp_top {st : MallocngState} (hsi : StateInv st) {a : BitVec 64} :
    ∀ n, ∀ g ∈ st.groups, g.nestingDepth < n → InFp g a → InTopGroup st a := by
  intro n
  induction n with
  | zero => intro g _ h; omega
  | succ n ih =>
    intro g hg hlt ha
    by_cases h0 : g.mapPages = 0
    · obtain ⟨p, hp⟩ := parent_of hsi hg h0
      exact ih p hp.1 (by have := hp.2.2.2.1; omega) (fp_child hsi hp ha)
    · exact ⟨g, hg, by omega, (fp_top_eq (by omega)).1 ha⟩


/-! ## User blocks -/

theorem mem_userBlocks {st : MallocngState} {e : BitVec 64 × Nat} (he : e ∈ userBlocks st) :
    ∃ h ∈ st.groups, ∃ j, ∃ hj : j < h.slots.length, ∃ aid req off,
      h.slots[j] = .userAlloc aid req off ∧ e = (h.slotAddr j + BitVec.ofNat 64 (16 * off), req) := by
  unfold userBlocks at he
  rw [List.mem_flatMap] at he
  obtain ⟨h, hh, he⟩ := he
  rw [List.mem_filterMap] at he
  obtain ⟨⟨sl, j⟩, hx, hfx⟩ := he
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hx
  obtain ⟨hj, hsl⟩ := hx
  cases sl with
  | free _ => simp at hfx
  | nestedGroup _ _ _ => simp at hfx
  | userAlloc aid req off =>
    simp only [Option.some.injEq] at hfx
    exact ⟨h, hh, j, hj, aid, req, off, hsl, hfx.symm⟩

theorem live_slot {st : MallocngState} {L : Live} (hsi : StateInv st) (habs : MAbs st L)
    {a : BitVec 64} (ha : InLive L a) :
    ∃ h ∈ st.groups, ∃ j, ∃ hj : j < h.slots.length, ∃ aid req off,
      h.slots[j] = .userAlloc aid req off ∧ 16 * off + req + 4 ≤ h.stride ∧
      InSlotInt h j off req a := by
  obtain ⟨e, he, hr⟩ := ha
  obtain ⟨h, hh, j, hj, aid, req, off, hs, rfl⟩ := mem_userBlocks ((List.Perm.mem_iff habs).1 he)
  have F := gfacts (si_wf hsi h hh)
  have hb := F.slot j hj off req (by rw [hs]; rfl)
  refine ⟨h, hh, j, hj, aid, req, off, hs, hb, ?_⟩
  have := slotAddr_toNat hsi hh hj off (by omega)
  unfold InRange at hr; unfold InSlotInt; simp only at hr; omega

theorem live_top {st : MallocngState} {L : Live} (hsi : StateInv st) (habs : MAbs st L)
    {a : BitVec 64} (ha : InLive L a) : InTopGroup st a := by
  obtain ⟨h, hh, j, hj, _, _, _, _, hb, hin⟩ := live_slot hsi habs ha
  exact fp_top hsi _ h hh (Nat.lt_succ_self _) (slotInt_fp hsi hh hj hb hin)

theorem meta_noLive {st : MallocngState} {env : HeapEnv} {rs : List (BitVec 64 × Nat)} {L : Live}
    (hsi : StateInv st) (hsep : MSep env st rs) (habs : MAbs st L) {a : BitVec 64}
    (ha : InMetaArea st a) : ¬ InLive L a := by
  intro hl
  have ht := live_top hsi habs hl
  have h3 := hsep.2.2.1 a ht
  rcases hsep.2.2.2.2.2.1 a ha with h | h
  · exact h3.1 h
  · exact h3.2 h


/-! ## Memory transfer -/

theorem readLe_congr {m m' : Memory} :
    ∀ n (a : BitVec 64), (∀ j < n, m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) →
      readLe m' a n = readLe m a n
  | 0, _, _ => rfl
  | n + 1, a, h => by
    unfold readLe
    have h0 := h 0 (by omega)
    simp only [BitVec.add_zero] at h0
    have e : ∀ j, a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := fun j => by bv_omega
    have hr : readLe m' (a + 1#64) n = readLe m (a + 1#64) n := by
      apply readLe_congr n (a + 1#64)
      intro j hj
      have := h (j + 1) (by omega)
      rw [e, this]
    rw [h0, hr]

theorem len_leBytes16 (v : BitVec 16) : (leBytes16 v).length = 2 := rfl

/-! ## Groups in memory -/

theorem sa_sub4 (g : GroupDesc) (idx : Nat) :
    g.slotAddr idx - 4#64 = g.groupAddr + BitVec.ofNat 64 (12 + idx * g.stride) := by
  unfold GroupDesc.slotAddr; bv_omega

theorem sa_off_sub4 (g : GroupDesc) (idx o : Nat) :
    g.slotAddr idx + BitVec.ofNat 64 (16 * o) - 4#64 =
      g.groupAddr + BitVec.ofNat 64 (12 + idx * g.stride + 16 * o) := by
  unfold GroupDesc.slotAddr; bv_omega

theorem sa_off (g : GroupDesc) (idx x : Nat) :
    g.slotAddr idx + BitVec.ofNat 64 x = g.groupAddr + BitVec.ofNat 64 (16 + idx * g.stride + x) := by
  unfold GroupDesc.slotAddr; rw [add_ofNat_add_q837l]

theorem se_sub5 (g : GroupDesc) (idx : Nat) :
    g.slotEndAddr idx - 5#64 = g.groupAddr + BitVec.ofNat 64 (7 + idx * g.stride + g.stride) := by
  unfold GroupDesc.slotEndAddr; rw [Nat.succ_mul]; bv_omega


/-! ## The context and `meta` areas -/

theorem inMeta_of {st : MallocngState} (hsi : StateInv st) {ma : MetaAreaDesc}
    (hma : ma ∈ st.metaAreas) {y : Nat} (hy : y < 4096) :
    InMetaArea st (ma.base + BitVec.ofNat 64 y) := by
  refine ⟨ma, hma, ?_⟩
  have := (si_metaAreas hsi ma hma).2.2.2.1
  unfold PURE_USER_VA_LIMIT at this
  unfold InRange; rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega

/-! ## The `auxv` clauses -/


/-! ## Static bytes -/

theorem heapStatic_image {a : BitVec 64} (h : HeapStatic a) : InImage a := by
  simp only [HeapStatic, InImage, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr] at *
  bv_omega

theorem libc_image {a : BitVec 64} (h : InRange libcAddr 0x68 a) : InImage a := by
  simp only [InImage, InRange, libcAddr] at *
  bv_omega

theorem libc_in (j : Nat) (x : Nat) (h : x + j < 0x68) :
    InRange libcAddr 0x68 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) := by
  simp only [InRange, libcAddr]; bv_omega

end Q812Fr2
end

section
-- module Solutions.Q837L.Q812.Wrap2
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 level 1: `malloc`, `free` and `realloc(NULL, n)` as tail calls

`malloc` and `free` are one `b` to `__libc_malloc_impl` / `__libc_free`; `realloc(NULL, n)` runs
ten instructions of `__libc_realloc` (saving and restoring `x29 x30 x21 x22` on the stack) and
branches to `__libc_malloc_impl` with `x0 = n`. Each contract follows from the callee's contract
(`minv_mallocImplOk_v2`, `minv_libcFreeOk_v2`) applied to the state at the tail branch's target.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812W2

/-! ## A tail call in lockstep -/

/-! ## Steps before the tail branch -/

/-! ## Return sites -/

/-! ## A state with only its program counter changed -/

/-! ## `malloc` -/

/-! ## `free` -/

/-! ## `realloc(NULL, n)`: the ten instructions before the tail branch -/

theorem addWC_add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  show ((0#65 + (y.zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x + y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

theorem e_nil (u u' : State) (i : Instr) (hd : u.dit = true) (hcov : isDitCovered i = true)
    (hb : instEffectsBase u u' i = []) : instEffects u u' i = [] := by
  unfold instEffects; rw [hd, hcov]; exact hb

theorem x_ldp (u : State) (d1 d2 : BitVec 5) (off : BitVec 64) (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem (u.sp + off) 8) (hr2 : Q772.RwN u.mem (u.sp + off + 8#64) 8)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false) :
    execInstPure (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp off)) u
      = { u with regs := ((u.regs.write d1 (u.mem.read64 (u.sp + off))).write d2
          (u.mem.read64 (u.sp + off + 8#64))), pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.Offset .sp off) = (u.sp + off, none) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canRead_rw hr1,
    Q772.canRead_rw hr2, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
    Mem.readSized, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h1, h2]

theorem e_ldp (u u' : State) (d1 d2 : BitVec 5) (off : BitVec 64) (hd : u.dit = true)
    (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem (u.sp + off) 8) (hr2 : Q772.RwN u.mem (u.sp + off + 8#64) 8) :
    instEffects u u' (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp off))
      = [.memRead (u.sp + off) 8, .memRead (u.sp + off + 8#64) 8] := by
  have e : (evalAddrMode u (.Offset .sp off)).1 = u.sp + off := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, pairMemWidth, MemWidth.bytes, Q772.canRead_rw hr1, Q772.canRead_rw hr2,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem x_ldpPost (u : State) (off : BitVec 64) (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem u.sp 8) (hr2 : Q772.RwN u.mem (u.sp + 8#64) 8) :
    execInstPure (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off)) u
      = { u with regs := ((u.regs.write 29 (u.mem.read64 u.sp)).write 30
          (u.mem.read64 (u.sp + 8#64))), sp := u.sp + off, pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.PostIndex .sp off) = (u.sp, some (.sp, u.sp + off)) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canRead_rw hr1,
    Q772.canRead_rw hr2, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
    Mem.readSized, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rfl

theorem e_ldpPost (u u' : State) (off : BitVec 64) (hd : u.dit = true)
    (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem u.sp 8) (hr2 : Q772.RwN u.mem (u.sp + 8#64) 8) :
    instEffects u u' (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off))
      = [.memRead u.sp 8, .memRead (u.sp + 8#64) 8] := by
  have e : (evalAddrMode u (.PostIndex .sp off)).1 = u.sp := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, pairMemWidth, MemWidth.bytes, Q772.canRead_rw hr1, Q772.canRead_rw hr2,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

/-! ## The states of the prefix -/

theorem al16 (x : BitVec 64) (h : x.toNat % 16 = 0) : (x &&& 15#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  show x.toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact h

theorem spAl (u : State) (h : u.sp.toNat % 16 = 0) : u.spAligned = true := by
  unfold CpuState.spAligned
  rw [show (0b1111#64 : BitVec 64) = 15#64 from rfl, al16 _ h]
  rfl

/-! ## What the stack writes keep -/

theorem img_got {a : BitVec 64} (h : InGot a) : InImage a := by
  unfold InGot at h; unfold InImage InRange
  have e1 : gotAddr.toNat = 0x100fe10 := rfl
  have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1] at h; rw [e2]; unfold gotLen at h; omega

theorem img_vmlock {a : BitVec 64} (h : InVmlock a) : InImage a := by
  unfold InVmlock InRange at h; unfold InImage InRange
  have e1 : vmlockAddr.toNat = 0x1011e20 := rfl
  have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1] at h; rw [e2]; omega

theorem img_frozen {a : BitVec 64} (h : FrozenStatic a) : InImage a := by
  rcases h with h | h | h | ⟨h, -⟩
  · exact img_got h
  · unfold InRange at h; unfold InImage InRange
    have e1 : libcAddr.toNat = 0x1010f78 := rfl
    have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
    rw [e1] at h; rw [e2]; omega
  · exact img_vmlock h
  · unfold InThreadDesc InRange at h; unfold InImage InRange
    have e1 : threadDescAddr.toNat = 0x1011088 := rfl
    have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
    rw [e1] at h; rw [e2]; omega

theorem mr_of {m m' : Memory} {x : BitVec 64} (hp : m'.perm x = m.perm x)
    (hv : m'.vmMeta x = m.vmMeta x) (hx : m.metaReadable x = true) : m'.metaReadable x = true := by
  unfold Mem.metaReadable at hx ⊢
  unfold Mem.perm at hp
  unfold Mem.vmMeta at hv
  rcases h1 : m.cells x with _ | ⟨_ | ⟨p, v⟩, b⟩ <;>
    rcases h2 : m'.cells x with _ | ⟨_ | ⟨p', v'⟩, b'⟩ <;>
    rw [h1] at hx hp hv <;> rw [h2] at hp hv <;> simp at hp hv ⊢
  simp only [] at hx
  rw [hv]; exact hx

/-! ## `realloc(NULL, n)` -/

end Q812W2
end

section
-- module Solutions.Q837L.Q812.Calloc1
/-!
# q812 `calloc`: stepping tools

One instruction of `calloc` (`0x100b238`–`0x100b318`), of the `malloc` stub, or of the leaf
`__malloc_allzerop` (`0x100cbb4`–`0x100cd20`), the same in both runs, inside a `calloc` call
entered at `s` (whose return addresses lie below `0x100b238`).

`RV E u X v dom ps`: the state `u` of the leaf `__malloc_allzerop` entered at `E`: at `X`, with
the registers of `dom` holding `v`, the flags `ps` (when known), and memory, stack pointer and
the registers above `x18` as at `E`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812C

/-! ## One step inside `calloc` -/

/-! ## Register files -/

theorem rd_wr (rf : RegFile) (i j : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read j = if j = i then v else rf.read j := rfl

/-! ## The leaf's states -/

end Q812C
end

section
-- module Solutions.Q837L.Q812.Calloc2
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 `calloc`: the leaf `__malloc_allzerop` (`0x100cbb4`–`0x100cd20`)

On a block `P` whose in-band header and group `meta` are as `mallocng` lays them out, the leaf
returns `1` exactly when the block's group is individually mapped (size class 63) or a trimmed
single-slot group, and `0` otherwise, reading only the header, the `meta`, the `meta_area` check
word, the secret and the size-class table.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812C

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).fst = x - y := by
  unfold AddWithCarry64; simp; bv_omega

end Q812C
end

section
-- module Solutions.Q837L.Q812.Calloc3
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 `calloc`: the inputs of `__malloc_allzerop` from the representation

For a user block `P` of a group `g` of the pure state `st` that `MRep` lays out in memory, the
bytes the leaf reads are the slot header, the group's `meta` pointer, the `meta` fields, the
`meta_area` check word and the context's secret (`AZ`), and the leaf returns `1` only for a group of
size class 63 or a trimmed single-slot group.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C

/-! ## Little-endian words from bytes -/

theorem or8 (a x : Nat) : a * 2 ^ 8 ||| x % 2 ^ 8 = a * 2 ^ 8 + x % 2 ^ 8 := by
  rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]

theorem le64 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
      v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, or8]
  have := v.isLt
  omega

theorem rwN_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : BytesAt m a bs)
    (n : Nat) (hn : n ≤ bs.length) : Q772.RwN m a n := fun i hi => (h i (by omega)).1

theorem u64_read {m : Memory} {a v : BitVec 64} (h : U64At m a v) :
    m.read64 a = v ∧ m.canRead a 8 = true := by
  refine ⟨?_, Q772.canRead_rw (rwN_of h 8 (Nat.le_refl _))⟩
  unfold Mem.read64
  rw [(h 0 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 1 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 2 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 3 (by simp [leBytes64, leBytes32, leBytes16])).2,
    (h 4 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 5 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 6 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 7 (by simp [leBytes64, leBytes32, leBytes16])).2]
  exact le64 v

/-! ## The flags word of a `meta` -/

/-! ## Read-only data: the size-class table -/

/-! ## Facts of a group -/

/-! ## The leaf's numeric hypotheses and its result -/

/-! ## The leaf's reads in two memories that agree on them -/

/-! ## The leaf's reads are the allocator's or the image's -/

end Q812C
end

section
-- module Solutions.Q837L.Q812.Extra3
/-!
# q812: generic facts about `MInv_v3` and `MExtra3`

Transfers between `MInv_v3`/`MInvZ_v3` and `MInv_v2`/`MInvZ_v2`, and preservation of `MExtra3`
under memory changes that keep permissions and VM metadata, and under pure-state changes that keep
every group's mapping (`groupAddr`, `mapPages`) and the `meta` bookkeeping.
-/

open ChachaPolyCt Arm64 Mng

namespace Q812X3

/-! ## Unpacking and packing -/

/-! ## `isAnon` is a function of `vmMeta` -/

theorem isAnon_eq (m : Memory) (a : BitVec 64) :
    m.isAnon a = match m.vmMeta a with
      | some v => v.anon
      | none => false := by
  unfold Mem.isAnon Mem.vmMeta
  rcases m.cells a with _ | ⟨_ | ⟨p, v⟩, x⟩ <;> rfl

theorem isAnon_congr {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.isAnon a = m.isAnon a := by
  rw [isAnon_eq, isAnon_eq, h]

/-! ## `MExtra3` under memory changes -/

/-! ## `MExtra3` under pure-state changes -/

end Q812X3
end

section
-- module Solutions.Q837L.Q812.Extra4
/-!
# q812: generic facts about `MInv_v4` and `AvailNotLazy`

Transfers between `MInv_v4`/`MInvZ_v4` and `MInv_v3`/`MInvZ_v3`, and preservation of `AvailNotLazy`
under memory changes that keep VM metadata (or only clear `lazyFree`), under `HeapFrame`, and under
pure-state changes that keep `availMetaAreas` and `availMetaAreaBrk`.
-/

open ChachaPolyCt Arm64 Mng

namespace Q812X4

/-! ## Unpacking and packing -/

/-! ## `isLazyFree` is a function of `vmMeta` -/

/-! ## `AvailNotLazy` under memory changes -/

/-! ## `AvailNotLazy` under pure-state changes -/

/-- `AvailNotLazy` for a new pure state with the same uncarved `meta_area` pages. -/
theorem availNotLazy_pure {s : State} {st st' : MallocngState} (hy : AvailNotLazy s st)
    (haa : st'.availMetaAreas = st.availMetaAreas)
    (hab : st'.availMetaAreaBrk = st.availMetaAreaBrk) : AvailNotLazy s st' := by
  intro i hi
  rw [hab]; rw [haa] at hi; exact hy i hi

end Q812X4
end

section
-- module Solutions.Q837L.Q812.Realloc3S
/-!
# q812 `realloc` over `MInv_v3`: tools for the `mremap` path

One instruction below the realloc frame (`cst2`, for the `mremap` wrapper, `__syscall_ret` and
`__errno_location`, whose pcs lie below `0x100b238`: these steps run with the stack pointer below
the call's entry stack pointer); the outcomes of a MAYMOVE `mremap` of a plain anonymous
read-write mapping (`mremap_out`); and the observables of `Mem.remapRw`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812R3S

open Q812C (TR)

/-! ## One step with the stack pointer below the entry's -/

theorem nns2 {t u : State} {pcv : BitVec 64} (hrun : u.status = .Running) (hpc : u.pc = pcv)
    (hsp : u.sp.toNat < t.sp.toNat) (hm : ¬ InMain pcv) : ¬ Arm64Ct.NStop InMain t u := by
  rintro ((⟨-, -, h1⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h | h)
  · rw [h1] at hsp; omega
  · rw [hrun] at h1; cases h1
  · rw [hrun] at h1; cases h1
  · omega
  · rw [hpc] at h; exact hm h

/-- One instruction, the same in both runs, with the next states given, the stack pointer strictly
below the entry's. -/
theorem cst2 {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (T : Bool → State)
    (hdec : decode (Q772.word o) = some i) (hg : Q772.Good S) (hpc : ∀ b, (S b).pc = pcv)
    (hsp : ∀ b, (S b).sp.toNat < (s b).sp.toNat)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (he : ∀ b, instEffects (S b) (T b) i = eff) (hc : Arm64Ct.Clean eff)
    (h : TR k s T Q)
    (ha : pcv = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain pcv := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q :=
  Arm64Ct.treach_step (base := 0x1001000#64) (code := scriptElfAt) (len := 0xe000)
    (by decide) (by decide) pcv o i eff (fun b _ => T b) hdec ha ho h4 hi hg hpc
    (fun b => nns2 (hg b).2.1 (hpc b) (hsp b) hpv) hx he hc h

/-! ## `mremap` -/


/-! ## `remapRw`'s observables -/

/-! ## Instructions of the wrapper, `__syscall_ret` and `__errno_location` -/


/-! ## Memory helpers -/


/-! ## More instruction forms -/

end Q812R3S
end

section
-- module Solutions.Q837L.Q812.L2Step
/-!
# q812 level 2: lockstep stepping inside the allocator's helper functions (Brief K, item 3)

`SV E u X SP m v ps O`: a run state `u` inside an internal call, at pc `X`, stack pointer `SP`,
memory `m`, every general register `j` holding `v j`, flags `ps` (when known), operating-system
state `O`, and the other fields as at the base state `E`. One step lemma per instruction shape
(`stR` register write, `stF` flags, `stJ` jump, `stStp`/`stStpPre`/`stStr` stores, `stLdp`/
`stLdpPost`/`stLdrSp`/`stLdr` loads, `stMrs`), each the same instruction in both runs, below the
entry stack pointer of the enclosing call (`TR k s`), so never a stop.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR rd_wr upd)

theorem SV.good {E u : State} {X SP : BitVec 64} {m : Memory} {v : BitVec 5 → BitVec 64}
    {ps : Option PState} {O : LinuxOsState} (h : SV E u X SP m v ps O) :
    Q772.Code u.mem ∧ u.status = .Running ∧ u.dit = true :=
  ⟨by rw [h.mem]; exact h.code, h.status, h.dit⟩

/-! ## The generic step -/

/-- One instruction, the same in both runs, below the enclosing call's entry stack pointer. -/
theorem gst {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (eff : List Effect) (T : Bool → State)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (he : ∀ b, instEffects (S b) (T b) i = eff) (hc : Arm64Ct.Clean eff)
    (h : TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q :=
  Q812R3S.cst2 X o i eff T hdec (fun b => (hS b).good) (fun b => (hS b).pc)
    (fun b => by rw [(hS b).sp]; exact hlt b) hx he hc h ha ho h4 hpv hi

/-! ## Step shapes -/

/-- A store: new memory `m' b`, next pc `Y`, effects `eff`. -/
theorem stM {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y SP' : BitVec 64) (m' : Bool → Memory) (eff : List Effect)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with mem := m' b, sp := SP', pc := Y })
    (he : ∀ b, instEffects (S b) (execInstPure i (S b)) i = eff) (hc : Arm64Ct.Clean eff)
    (hcode : ∀ b, Q772.Code (m' b))
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP' (m' b) (v b) (ps b) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q := by
  refine gst hS hlt o i eff _ hdec (fun b => rfl) he hc (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  rw [hx b]
  exact ⟨rfl, rfl, rfl, H.regs, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os,
    hcode b⟩

/-- A load or a pair load: registers `R b` (as the function `v'`), stack pointer `SP'`, next pc
`Y`, effects `eff`. -/
theorem stL {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y SP' : BitVec 64) (R : Bool → RegFile)
    (v' : Bool → BitVec 5 → BitVec 64) (eff : List Effect)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with regs := R b, sp := SP', pc := Y })
    (hR : ∀ b j, (R b).read j = v' b j)
    (he : ∀ b, instEffects (S b) (execInstPure i (S b)) i = eff) (hc : Arm64Ct.Clean eff)
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP' (m b) (v' b) (ps b) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q := by
  refine gst hS hlt o i eff _ hdec (fun b => rfl) he hc (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  rw [hx b]
  exact ⟨rfl, rfl, H.mem, hR b, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os,
    H.code⟩

/-! ## Instruction semantics -/

theorem x_ret (u : State) :
    execInstPure (.ret (.gpr 30#5)) u = { u with pc := u.regs.read 30 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.setPC]

theorem x_movz (u : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W64 .MOVZ (.gpr d) imm 0) u
      = { u with regs := u.regs.write d (imm.zeroExtend 64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem x_movz32 (u : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm 0) u
      = { u with regs := u.regs.write d ((imm.zeroExtend 32).zeroExtend 64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem x_subi (u : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (u.regs.read n - BitVec.setWidth 64 imm), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, Q812C.awc_sub]

/-! ## Stores and loads at the stack pointer -/

section mem

variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

theorem sv_spAl (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b)) (hal : SP.toNat % 16 = 0)
    (b : Bool) : (S b).spAligned = true := Q812W2.spAl _ (by rw [(hS b).sp]; exact hal)

theorem sv_rwN (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b)) {a : BitVec 64} {n : Nat}
    (h : ∀ b, Q772.RwN (m b) a n) (b : Bool) : Q772.RwN (S b).mem a n := by
  rw [(hS b).mem]; exact h b

/-- `ldp xd1, xd2, [sp, #off]` -/
theorem stLdp (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (d1 d2 : BitVec 5) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp off)))
    (hr1 : ∀ b, Q772.RwN (m b) (SP + off) 8) (hr2 : ∀ b, Q772.RwN (m b) (SP + off + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' SP (m b)
      (upd (upd (v b) d1 ((m b).read64 (SP + off))) d2 ((m b).read64 (SP + off + 8#64)))
      (ps b) (O b)) → TR k s T Q)
    (hd1 : (d1 == 31#5) = false := by decide) (hd2 : (d2 == 31#5) = false := by decide)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q1 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr1 b
  have q2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr2 b
  refine stL hS hlt o _ X' SP
    (fun b => ((S b).regs.write d1 ((S b).mem.read64 (SP + off))).write d2 ((S b).mem.read64 (SP + off + 8#64)))
    _ [.memRead (SP + off) 8, .memRead (SP + off + 8#64) 8]
    hdec (fun b => ?_) (fun b j => ?_) (fun b => ?_) (Q772.clean_read2 _ _ _ _) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_ldp _ _ _ _ (hal' b) (q1 b) (q2 b) hd1 hd2, (hS b).sp, (hS b).pc, hX']
  · show (((S b).regs.write d1 _).write d2 _).read j = _
    rw [rd_wr, rd_wr, (hS b).mem]; unfold upd
    split
    · rfl
    · split
      · rfl
      · exact (hS b).regs j
  · rw [Q812W2.e_ldp _ _ _ _ _ (hS b).dit (hal' b) (q1 b) (q2 b), (hS b).sp]

/-- `ldp x29, x30, [sp], #off` -/
theorem stLdpPost (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off)))
    (hr1 : ∀ b, Q772.RwN (m b) SP 8) (hr2 : ∀ b, Q772.RwN (m b) (SP + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' (SP + off) (m b)
      (upd (upd (v b) 29 ((m b).read64 SP)) 30 ((m b).read64 (SP + 8#64)))
      (ps b) (O b)) → TR k s T Q)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q1 : ∀ b, Q772.RwN (S b).mem (S b).sp 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr1 b
  have q2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr2 b
  refine stL hS hlt o _ X' (SP + off)
    (fun b => ((S b).regs.write 29 ((S b).mem.read64 SP)).write 30 ((S b).mem.read64 (SP + 8#64)))
    _ [.memRead SP 8, .memRead (SP + 8#64) 8]
    hdec (fun b => ?_) (fun b j => ?_) (fun b => ?_) (Q772.clean_read2 _ _ _ _) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_ldpPost _ _ (hal' b) (q1 b) (q2 b), (hS b).sp, (hS b).pc, hX']
  · show (((S b).regs.write 29 _).write 30 _).read j = _
    rw [rd_wr, rd_wr, (hS b).mem]; unfold upd
    split
    · rfl
    · split
      · rfl
      · exact (hS b).regs j
  · rw [Q812W2.e_ldpPost _ _ _ (hS b).dit (hal' b) (q1 b) (q2 b), (hS b).sp]

end mem

/-! ## Casting a view -/

/-! ## Stack windows -/

end Q812L2
end

section
-- module Solutions.Q837L.Q812.CoreFreeV4_1
/-!
# q812 `__libc_free` (Brief M): stepping tools

`gst0`: one instruction at the entry stack pointer (before the prologue, and the final `ret`), not
a stop since its pc is not the return address. `stSvc2`, `svK2`, `vmwaitRun2`, `munmapRun2`: the
`L2Kern`/`L2Sub`/`L2Wrap` runs with the stack pointer strictly below the entry's in place of a
bound on the return address (free's caller `realloc` returns to `0x100cfb0`), and the `vmlock`
word off the stack window in place of a bound on the stack pointer.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4


open Q812C (TR rd_wr upd)
open Q812L2

theorem nns0 {t u : State} {pcv : BitVec 64} (hrun : u.status = .Running) (hpc : u.pc = pcv)
    (hra : pcv ≠ t.regs.read 30) (hsp : u.sp.toNat ≤ t.sp.toNat) (hm : ¬ InMain pcv) :
    ¬ Arm64Ct.NStop InMain t u := by
  rintro ((⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h | h)
  · rw [hpc] at h1; exact hra h1
  · rw [hrun] at h1; cases h1
  · rw [hrun] at h1; cases h1
  · omega
  · rw [hpc] at h; exact hm h

/-- One instruction at a stack pointer at most the entry's, its pc not the return address. -/
theorem gst0 {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hle : ∀ b, SP.toNat ≤ (s b).sp.toNat) (hra : ∀ b, X ≠ (s b).regs.read 30)
    (o : Nat) (i : Instr) (eff : List Effect) (T : Bool → State)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (he : ∀ b, instEffects (S b) (T b) i = eff) (hc : Arm64Ct.Clean eff)
    (h : TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q :=
  Arm64Ct.treach_step (base := 0x1001000#64) (code := scriptElfAt) (len := 0xe000)
    (by decide) (by decide) X o i eff (fun b _ => T b) hdec ha ho h4 hi (fun b => (hS b).good)
    (fun b => (hS b).pc)
    (fun b => nns0 (hS b).good.2.1 (hS b).pc (hra b) (by rw [(hS b).sp]; exact hle b) hpv) hx he hc h


end Q812CF4
end

section
-- module Solutions.Q837L.Q812.CoreFreeV4_2
/-!
# q812 `__libc_free` (Brief M): the inlined `get_meta` and `get_nominal_size`

From `0x100b7f8` (after the prologue, `x0 = p`) through the in-band header, the group `meta`, its
`mem` back pointer, `last_idx`, the `avail_mask`/`freed_mask` checks, the `meta_area` check word,
the size-class checks and the nominal-size checks (`0x100b934`–`0x100b9cc`, `0x100bad4`–
`0x100bb18`), reading what `Q812Re.DF` describes, to `0x100b9d0` with `x19 = meta`,
`x20 = idx`, `x9 = last_idx`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4


open Q812C (TR rd_wr upd AZ fsub64 fsub32 flog)
open Q812L2
open Q812Re (gBase)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- A load of `sz` bytes at `ea` into `d`. -/
theorem sLd (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (x : Bool → BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldr w sz false (.gpr d) addr))
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, (m b).canRead ea sz.bytes = true)
    (hv : ∀ b, Q772.ldVal w ((m b).readSized sz false ea) = x b)
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) (X + 4#64) SP (m b) (upd (v b) d (x b)) (ps b) (O b)) → TR k s T Q)
    (hal : ∀ u : State, checkAddrSPAligned u addr = true := by intro; rfl)
    (hd : (d == 31#5) = false := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have hrS : ∀ b, (S b).mem.canRead ea sz.bytes = true := fun b => by rw [(hS b).mem]; exact hr b
  refine stL hS hlt o _ (X + 4#64) SP (fun b => (S b).regs.write d (x b))
    (fun b => upd (v b) d (x b)) [.memRead ea sz.bytes] hdec (fun b => ?_) (fun b j => ?_)
    (fun b => ?_) (Q772.clean_read _ _) h ha ho h4 hpv (by simp)
  · rw [Q772.exec_ldr (S b) w sz d addr ea (x b) hd (hal _) (hea b) (hrS b)
      (by rw [(hS b).mem]; exact hv b), (hS b).pc, ← (hS b).sp]
  · show ((S b).regs.write d (x b)).read j = _
    rw [rd_wr, (hS b).regs]; rfl
  · exact Q772.eff_ldr _ _ w sz _ addr ea (hS b).dit (hal _) (by rw [hea b]) (hrS b)

end

end Q812CF4
end

section
-- module Solutions.Q837L.Q812.CoreFreeV4_12
/-!
# q812 `__libc_free` (Brief M): the epilogue, the frame's reads, and memories of the two runs

* `pM_rd`: the five saved registers read back from the prologue's frame;
* `ML`: two memories agree outside `A`; kept by equal writes and by any writes inside `A`;
* `epiRun`: `ldp x19, x20, [sp, #0x10]; ldr x21, [sp, #0x20]; ldp x29, x30, [sp], #0x30; ret`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd)
open Q812L2

/-! ## The frame -/

/-! ## Two runs' memories -/

section
variable {A : BitVec 64 → Prop} {m₁ m₂ : Memory}

theorem ML.w8 (h : ML A m₁ m₂) (x : BitVec 64) (v : BitVec 8) : ML A (m₁.write8 x v) (m₂.write8 x v) := by
  intro a ha
  rw [Q772.read8_write8, Q772.read8_write8]
  split
  · rfl
  · exact h a ha

theorem ML.w32 (h : ML A m₁ m₂) (x : BitVec 64) (v : BitVec 32) :
    ML A (m₁.write32 x v) (m₂.write32 x v) := by
  unfold Mem.write32; exact (((h.w8 _ _).w8 _ _).w8 _ _).w8 _ _

end

/-! ## The epilogue -/

end Q812CF4
end

section
-- module Solutions.Q837L.Q812.CoreFreeV4_23
/-!
# q812 `__libc_free` (Brief M): the representation carried over byte by byte

`Ag m m' a` and the representation pieces under it (copied from `Q812My`, `Realloc3Y4`, which this
file does not import); `mrep_ag`, `mbody_ag`: `MRep`, `MBody` carried to a memory that agrees on the
allocator's regions, the image and the live blocks, with the permissions of `others` kept (the
`munmap` of a range off all of them, and stack writes).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812CF4

open Q812CF

theorem Ag.isRw {m m' : Memory} {a : BitVec 64} (h : Ag m m' a) (hr : IsRw m a) : IsRw m' a :=
  Q772.isRw_congr_q837l ⟨h.1, h.2.1⟩ hr

theorem bytesAt_ag {m m' : Memory} {P : BitVec 64 → Prop} (hP : ∀ a, P a → Ag m m' a)
    {a : BitVec 64} {bs : List (BitVec 8)} (h : ∀ i < bs.length, P (a + BitVec.ofNat 64 i))
    (hb : BytesAt m a bs) : BytesAt m' a bs := by
  intro i hi
  obtain ⟨h1, h2⟩ := hb i hi
  have := hP _ (h i hi)
  exact ⟨this.isRw h1, by rw [this.2.2]; exact h2⟩

theorem bytesAt_agO {m m' : Memory} (G : BitVec 64) {Q : Nat → Prop}
    (hQ : ∀ y, Q y → Ag m m' (G + BitVec.ofNat 64 y)) (x : Nat) {bs : List (BitVec 8)}
    (h : ∀ i < bs.length, Q (x + i)) (hb : BytesAt m (G + BitVec.ofNat 64 x) bs) :
    BytesAt m' (G + BitVec.ofNat 64 x) bs :=
  bytesAt_ag (P := fun a => ∃ y, Q y ∧ a = G + BitVec.ofNat 64 y)
    (fun a ⟨y, hy, e⟩ => e ▸ hQ y hy) (fun i hi => ⟨x + i, h i hi, add_ofNat_add_q837l _ _ _⟩) hb

theorem bytesAt_agO0 {m m' : Memory} (G : BitVec 64) {Q : Nat → Prop}
    (hQ : ∀ y, Q y → Ag m m' (G + BitVec.ofNat 64 y)) {bs : List (BitVec 8)}
    (h : ∀ i < bs.length, Q i) (hb : BytesAt m G bs) : BytesAt m' G bs :=
  bytesAt_ag (P := fun a => ∃ y, Q y ∧ a = G + BitVec.ofNat 64 y)
    (fun a ⟨y, hy, e⟩ => e ▸ hQ y hy) (fun i hi => ⟨i, h i hi, rfl⟩) hb

/-! ## Groups -/

theorem slotRep_ag {m m' : Memory} {g : GroupDesc} (F : GFacts g) {idx : Nat}
    (hidx : idx < g.slots.length)
    (hb : ∀ y, 12 + idx * g.stride ≤ y → y < 12 + idx * g.stride + g.stride →
      Ag m m' (g.groupAddr + BitVec.ofNat 64 y))
    (h : SlotRep m g (g.slots[idx]) idx) : SlotRep m' g (g.slots[idx]) idx := by
  have hbnd := F.slot idx hidx
  have hS := F.stride
  have hb' : ∀ y, (12 + idx * g.stride ≤ y ∧ y < 12 + idx * g.stride + g.stride) →
      Ag m m' (g.groupAddr + BitVec.ofNat 64 y) := fun y hy => hb y hy.1 hy.2
  generalize g.slots[idx] = sl at h hbnd ⊢
  cases sl with
  | free hdr =>
    cases hdr with
    | none =>
      dsimp only [SlotRep] at h ⊢; rw [sa_sub4] at *
      exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp at hi; omega⟩) h
    | some p =>
      obtain ⟨b3, off16⟩ := p
      dsimp only [SlotRep] at h ⊢; rw [sa_sub4] at *
      exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes16] at hi; omega⟩) h
  | userAlloc aid req off =>
    have hor := hbnd off req rfl
    dsimp only [SlotRep] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_⟩
    · unfold SlotPrefixRep at h1 ⊢
      split
      · rename_i h0
        rw [if_pos h0, sa_sub4] at h1; rw [sa_sub4]
        exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [ibHeaderBytes, len_leBytes16] at hi; omega⟩) h1
      · rename_i h0
        rw [if_neg h0, sa_sub4, sa_off_sub4] at h1; rw [sa_sub4, sa_off_sub4]
        exact ⟨bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes16] at hi; omega⟩) h1.1,
          bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [ibHeaderBytes, len_leBytes16] at hi; omega⟩) h1.2⟩
    · unfold SlotSuffixRep at h2 ⊢
      rw [sa_off, se_sub5] at *
      split
      · trivial
      · rename_i h0; rw [if_neg h0] at h2
        split
        · rename_i h1'; rw [if_pos h1'] at h2
          exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp at hi; omega⟩) h2
        · rename_i h1'; rw [if_neg h1'] at h2
          split
          · rename_i h2'; rw [if_pos h2'] at h2
            exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes32_q837l] at hi; omega⟩) h2
          · rename_i h2'; rw [if_neg h2'] at h2
            exact ⟨bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp at hi; omega⟩) h2.1,
              bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes32_q837l] at hi; omega⟩) h2.2⟩
  | nestedGroup cid preq off =>
    have hor := hbnd off preq rfl
    dsimp only [SlotRep] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_⟩
    · unfold SlotPrefixRep at h1 ⊢
      split
      · rename_i h0
        rw [if_pos h0, sa_sub4] at h1; rw [sa_sub4]
        exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes16] at hi; omega⟩) h1
      · rename_i h0
        rw [if_neg h0, sa_sub4, sa_off_sub4] at h1; rw [sa_sub4, sa_off_sub4]
        exact ⟨bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes16] at hi; omega⟩) h1.1,
          bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes16] at hi; omega⟩) h1.2⟩
    · unfold SlotSuffixRep at h2 ⊢
      rw [sa_off, se_sub5] at *
      split
      · trivial
      · rename_i h0; rw [if_neg h0] at h2
        split
        · rename_i h1'; rw [if_pos h1'] at h2
          exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp at hi; omega⟩) h2
        · rename_i h1'; rw [if_neg h1'] at h2
          split
          · rename_i h2'; rw [if_pos h2'] at h2
            exact bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes32_q837l] at hi; omega⟩) h2
          · rename_i h2'; rw [if_neg h2'] at h2
            exact ⟨bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp at hi; omega⟩) h2.1,
              bytesAt_agO _ hb' _ (fun i hi => ⟨by omega, by simp [len_leBytes32_q837l] at hi; omega⟩) h2.2⟩

/-- A group whose footprint and `meta` agree. -/
theorem groupRep_ag {m m' : Memory} {g : GroupDesc} (F : GFacts g)
    (hb : ∀ y, y < fpLen g → Ag m m' (g.groupAddr + BitVec.ofNat 64 y))
    (hm : ∀ y, y < 40 → Ag m m' (g.metaAddr + BitVec.ofNat 64 y))
    (h : GroupRep m g) : GroupRep m' g := by
  dsimp only [GroupRep] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have hfp := F.fp
  have hS := F.stride
  have hm' : ∀ y, y < 40 → Ag m m' (g.metaAddr + BitVec.ofNat 64 y) := hm
  have hb' : ∀ y, y < fpLen g → Ag m m' (g.groupAddr + BitVec.ofNat 64 y) := hb
  have a8 := hb 8 (by omega)
  simp only [BitVec.ofNat] at a8
  refine ⟨bytesAt_agO0 _ hm' (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h1,
    bytesAt_agO _ hm' 8 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h2,
    bytesAt_agO _ hm' 16 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h3,
    bytesAt_agO _ hm' 24 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) h4,
    bytesAt_agO _ hm' 28 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) h5,
    bytesAt_agO _ hm' 32 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h6,
    bytesAt_agO0 _ hb' (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h7,
    (hb 8 (by omega)).isRw h8, by rw [(hb 8 (by omega)).2.2]; exact h9,
    ?_, fun idx hidx => slotRep_ag F hidx (fun y y1 y2 => hb y (by
      have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by have := F.len; omega)
      omega)) (h11 idx hidx), ?_, ?_⟩
  · intro i hi
    have := (hb (9 + i) (by omega))
    rw [← add_ofNat_add_q837l] at this
    exact this.isRw (h10 i hi)
  · intro hpos
    obtain ⟨e1, e2⟩ := h12 hpos
    have ht := F.top hpos
    have hfl : fpLen g = g.mapPages * 4096 := by unfold fpLen; simp [hpos]
    refine ⟨bytesAt_agO _ hb' _ (fun i hi => by simp at hi; omega) e1, fun i hi => ?_⟩
    exact (hb i (by omega)).isRw (e2 i hi)
  · intro h0 hlt
    have : fpLen g = g.nestedBytes := by unfold fpLen; simp [h0]
    exact bytesAt_agO _ hb' _ (fun i hi => by simp at hi; omega) (h13 h0 hlt)

theorem metaAreaRep_ag {m m' : Memory} {st : MallocngState} (hsi : StateInv st)
    {ma : MetaAreaDesc} (hma : ma ∈ st.metaAreas)
    (hpv : ∀ y, y < 4096 → (m'.perm (ma.base + BitVec.ofNat 64 y) = m.perm (ma.base + BitVec.ofNat 64 y) ∧
      m'.vmMeta (ma.base + BitVec.ofNat 64 y) = m.vmMeta (ma.base + BitVec.ofNat 64 y)))
    (hag : ∀ y, y < 24 → Ag m m' (ma.base + BitVec.ofNat 64 y))
    (h : MetaAreaRep m st.secret ma) : MetaAreaRep m' st.secret ma := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨fun i hi => Q772.isRw_congr_q837l (hpv i hi) (h1 i hi),
    bytesAt_agO0 _ hag (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h2,
    fun hn => bytesAt_agO _ hag 8 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) (h3 hn),
    bytesAt_agO _ hag 16 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) h4⟩


/-! ## `MRep` and `MBody` byte by byte -/

end Q812CF4
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_A
/-!
# q812 `__malloc_alloc_meta` (Brief R): the call's context and its stop

* `APre`, `APost`: the contract's pre- and postcondition (`ml2_allocMetaOk_v3`);
* `AC`: what both runs have at the entry;
* `QA`: the stop condition `ctCallOut_of_treach` asks;
* `finalA`: `QA` at a return.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CF4 (Ag)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem AC.sec (c : AC env p s) (b : Bool) : MSecPre env p (s b) := (c.pre b).2.2.2.1

theorem AC.sp (c : AC env p s) (b : Bool) : (s b).sp = (s false).sp := by
  cases b
  · rfl
  · exact c.low.2.2.2.2.2.2.2.1.symm

theorem AC.x30 (c : AC env p s) (b : Bool) : (s b).regs.read 30 = (s false).regs.read 30 := by
  cases b
  · rfl
  · exact (c.low.1 30 (c.sec false).2.1).symm

theorem AC.ra_ne (c : AC env p s) (b : Bool) (X : BitVec 64) (h1 : 0x100bb2c ≤ X.toNat)
    (h2 : X.toNat < 0x100be24) : X ≠ (s b).regs.read 30 := by
  intro e
  have := c.ra b
  rw [← e] at this
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at this
  rcases this with rfl | rfl
  · simp at h2
  · simp at h2

theorem heapStatic_not_frozen {a : BitVec 64} (h : HeapStatic a) : ¬ FrozenStatic a := by
  intro hf
  simp only [HeapStatic, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr] at h
  simp only [FrozenStatic, InGot, InRange, libcAddr, InVmlock, vmlockAddr, InThreadDesc,
    threadDescAddr, gotAddr, gotLen] at hf
  have e1 : (0x1011218#64 : BitVec 64).toNat = 0x1011218 := rfl
  have e2 : (0x1011000#64 : BitVec 64).toNat = 0x1011000 := rfl
  have e3 : (0x1011004#64 : BitVec 64).toNat = 0x1011004 := rfl
  rcases h with h | h | h <;> rcases hf with f | f | f | ⟨f, -⟩ <;> simp_all <;> omega

theorem heapStatic_not_got {a : BitVec 64} (h : HeapStatic a) : ¬ InGot a := fun hg =>
  heapStatic_not_frozen h (Or.inl hg)

/-- The image stays loaded when every changed byte off the image was unmapped or not frozen,
and inside the image only the allocator's read-write static data changes. -/
theorem imageLoaded_img {s s' : State} (h : ImageLoaded s)
    (himg : ∀ a, InImage a → s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a ∧
      (¬ HeapStatic a → s'.mem.read8 a = s.mem.read8 a))
    (hfz : ∀ a, ¬ InImage a → ¬ Ag s.mem s'.mem a → ∀ q, s.mem.perm a = some q → q.frozen = false)
    (hrw : ∀ a, HeapStatic a → IsRw s.mem a) :
    ImageLoaded s' := by
  have key : ∀ a q, s.mem.perm a = some q → q.frozen = true → ¬ InGot a → Ag s.mem s'.mem a := by
    intro a q hq hf hg
    by_cases hi : InImage a
    · obtain ⟨h1, h2, h3⟩ := himg a hi
      refine ⟨h1, h2, h3 fun hs => ?_⟩
      have := (hrw a hs).1
      rw [this] at hq
      cases hq; exact absurd hf (by decide)
    · exact Classical.byContradiction fun hn => by
        have := hfz a hi hn q hq
        rw [hf] at this; cases this
  refine ⟨fun r hr hfr i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨a, b, c⟩ := h.1 r hr hfr i hi
    by_cases hg : InGot (r.start + BitVec.ofNat 64 i)
    · obtain ⟨h1, h2, h3⟩ := himg _ (Q812W2.img_got hg)
      exact ⟨h1.trans a, Q812W2.mr_of h1 h2 b, (h3 (fun hs => heapStatic_not_got hs hg)).trans c⟩
    · have hg' := key _ _ a hfr hg
      exact ⟨hg'.1.trans a, Q812W2.mr_of hg'.1 hg'.2.1 b, hg'.2.2.trans c⟩
  · obtain ⟨a, b, c⟩ := h.2 i hi
    have hg : InGot (gotAddr + BitVec.ofNat 64 i) := by
      have hi' : i < 0x68 := hi
      unfold InGot
      rw [Q772.toNat_add_of gotAddr i (by show 0x100fe10 + i < 2 ^ 64; omega)]
      exact ⟨Nat.le_add_right _ _, by show 0x100fe10 + i < 0x100fe10 + 0x68; omega⟩
    obtain ⟨h1, h2, h3⟩ := himg _ (Q812W2.img_got hg)
    exact ⟨h1.trans a, Q812W2.mr_of h1 h2 b, (h3 (fun hs => heapStatic_not_got hs hg)).trans c⟩

/-- `QA` at a return. -/
theorem finalA (c : AC env p s) {T : Bool → State} {M : Bool → Memory}
    {r : Bool → BitVec 5 → BitVec 64} {O : Bool → LinuxOsState} (w : MOut)
    (hT : ∀ b, Q812L2.SV (s b) (T b) ((s b).regs.read 30) (s b).sp (M b) (r b) none (O b))
    (hr : ∀ b (j : BitVec 5), 19 ≤ j.toNat → r b j = (s b).regs.read j)
    (hr0 : r false 0#5 = r true 0#5)
    (himg : ∀ b a, InImage a → (M b).perm a = (s b).mem.perm a ∧
      (M b).vmMeta a = (s b).mem.vmMeta a ∧ (¬ HeapStatic a → (M b).read8 a = (s b).mem.read8 a))
    (hfz : ∀ b a, ¬ InImage a → ¬ Ag (s b).mem (M b) a → ∀ q, (s b).mem.perm a = some q →
      q.frozen = false)
    (hpe : ∀ a, (M false).perm a = (M true).perm a)
    (hve : ∀ a, (M false).vmMeta a = (M true).vmMeta a)
    (hML : ∀ a, ¬ (mSecOut p (fun i => i = 0#5) (s false)).mem a →
      (M false).read8 a = (M true).read8 a)
    (hos : Arm64Ct.OsLowEq (O false) (O true))
    (hpost : ∀ b, APost env p w (s b) (T b)) :
    QA env p s T := by
  have hld : ∀ b, ImageLoaded (T b) := fun b => by
    refine imageLoaded_img (c.ld b) (fun a ha => ?_) (fun a ha hn => ?_)
      (fun a ha => ctx_rw_q837l (c.mb_q837l b).1.1 ha)
    · rw [(hT b).mem]; exact himg b a ha
    · rw [(hT b).mem] at hn; exact hfz b a ha hn
  obtain ⟨lr, lvl, lvh, lf, lp, lv, lm, lsp, lpc, ltp, lfp, ldit, lex, lst, los⟩ := c.low
  refine ⟨fun b => Or.inl ⟨(hT b).status, (hT b).pc, (hT b).sp⟩, hld false, hld true, w, ?_,
    fun b => ?_⟩
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(hT false).regs, (hT true).regs]
      simp only [mSecOut, Arm64Ct.Secrets.afterCall, not_or, not_and, Decidable.not_not] at hi
      by_cases h19 : 19 ≤ i.toNat
      · rw [hr false i h19, hr true i h19]; exact lr i hi.1
      · have : i = 0#5 := hi.2 (by omega)
        subst this; exact hr0
    · rw [(hT false).vregs, (hT true).vregs]
      simp only [mSecOut, Arm64Ct.Secrets.afterCall, not_or, Decidable.not_not] at hi
      exact lvl i hi.1
    · rw [(hT false).mem, (hT true).mem]; exact hpe a
    · rw [(hT false).mem, (hT true).mem]; exact hve a
    · rw [(hT false).mem, (hT true).mem]; exact hML a ha
    · rw [(hT false).sp, (hT true).sp]; exact lsp
    · rw [(hT false).pc, (hT true).pc]; exact lr 30 (c.sec false).2.1
    · rw [(hT false).tp, (hT true).tp]; exact ltp
    · rw [(hT false).fpsr, (hT true).fpsr]; exact lfp
    · rw [(hT false).dit, (hT true).dit]
    · rw [(hT false).excl, (hT true).excl]; exact lex
    · rw [(hT false).status, (hT true).status]
    · rw [(hT false).os, (hT true).os]; exact hos
  · have h := hT b
    refine ⟨⟨h.tp, fun a ha => ?_, fun a ha => ?_⟩, by rw [h.dit, c.dit b], hpost b⟩
    · rw [h.mem]; exact ⟨(himg b a ha).1, (himg b a ha).2.1⟩
    · rw [h.mem]
      exact (himg b a (Q812W2.img_frozen ha)).2.2 (fun hs => heapStatic_not_frozen hs ha)

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_B
/-!
# q812 `__malloc_alloc_meta` (Brief R): words, slots and rings

Generic word facts (`u64_w64`, `u32_w32`, `bytesAt_wrote`), the geometry of carved `meta` slots
(`SlotOf`: 40-byte slots of distinct addresses are apart, off every `meta_area` header, inside a
`meta_area` page, off groups' mappings, live blocks, `others` and the image), and the free ring with
its head removed (`ringPrev_tail`, `ringNext_tail`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag)

/-! ## Words -/

theorem u32_w32 {m : Memory} {a : BitVec 64} (v : BitVec 32) (h : Q772.RwN m a 4) :
    U32At (m.write32 a v) a v := by
  intro i hi
  have hi4 : i < 4 := by simpa [leBytes32] using hi
  refine ⟨(Q772.Wrote.w32 (A := fun _ => True) v (fun _ _ => trivial) h).isRw_q837l (h i hi4), ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  unfold Mem.write32
  rcases this with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [Q772.read8_write8, BitVec.add_right_inj, if_true,
      if_false] <;> rfl

theorem bytesAt_wrote {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} {bs : List (BitVec 8)}
    (W : Q772.Wrote A m m') (h : ∀ i, i < bs.length → ¬ A (a + BitVec.ofNat 64 i))
    (hb : BytesAt m a bs) : BytesAt m' a bs := fun i hi =>
  ⟨W.isRw_q837l (hb i hi).1, by rw [W.rd _ (h i hi)]; exact (hb i hi).2⟩

/-! ## Ranges -/

theorem inRange_mono {x y : BitVec 64} {n k a : Nat} {z : BitVec 64}
    (h : InRange x n z) (h1 : y.toNat ≤ x.toNat) (h2 : x.toNat + n ≤ y.toNat + k) : InRange y k z := by
  unfold InRange at *; omega

/-! ## Carved `meta` slots -/

theorem ma_nat {st : MallocngState} (hsi : StateInv st) {ma : MetaAreaDesc} (hma : ma ∈ st.metaAreas) :
    ma.base.toNat % 4096 = 0 ∧ 65536 ≤ ma.base.toNat ∧ ma.base.toNat + 4096 ≤ 2 ^ 48 ∧
      ma.carvedSlots ≤ 101 := by
  obtain ⟨-, h2, h3, h4, h5⟩ := si_metaAreas hsi ma hma
  unfold PURE_MMAP_MIN_ADDR at h3; unfold PURE_USER_VA_LIMIT at h4; unfold META_AREA_NSLOTS at h5
  exact ⟨h2, h3, h4, h5⟩

theorem SlotOf.at {st : MallocngState} (hsi : StateInv st) {x : BitVec 64} (h : SlotOf st x) :
    SlotAt st x := by
  obtain ⟨ma, hma, k, hk, rfl⟩ := h
  exact ⟨ma, hma, k, by have := (ma_nat hsi hma).2.2.2; omega, rfl⟩

theorem slot_nat {st : MallocngState} (hsi : StateInv st) {x : BitVec 64} (h : SlotAt st x) :
    ∃ ma k, SlotNat st x ma k := by
  obtain ⟨ma, hma, k, hk, rfl⟩ := h
  obtain ⟨h2, h3, h4, h5⟩ := ma_nat hsi hma
  exact ⟨ma, k, ⟨hma, hk, by rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega, h2, h3, h4⟩⟩

theorem pages_apart {a b : Nat} (ha : a % 4096 = 0) (hb : b % 4096 = 0) (h : a ≠ b) :
    a + 4096 ≤ b ∨ b + 4096 ≤ a := by
  have e1 := Nat.div_add_mod a 4096
  have e2 := Nat.div_add_mod b 4096
  have : a / 4096 ≠ b / 4096 := fun e => h (by omega)
  rcases Nat.lt_or_gt_of_ne this with h1 | h1 <;> omega

theorem slot_sep {st : MallocngState} (hsi : StateInv st) {x y : BitVec 64} (hx : SlotAt st x)
    (hy : SlotAt st y) (hne : x ≠ y) {a : BitVec 64} (ha : InRange x 40 a) : ¬ InRange y 40 a := by
  obtain ⟨ma, k, X⟩ := slot_nat hsi hx
  obtain ⟨mb, j, Y⟩ := slot_nat hsi hy
  intro hb
  unfold InRange at ha hb
  have hxy : x.toNat ≠ y.toNat := fun e => hne (BitVec.eq_of_toNat_eq e)
  have := X.eq; have := Y.eq; have := X.klt; have := Y.klt
  by_cases hb : ma.base.toNat = mb.base.toNat
  · omega
  · have := pages_apart X.al Y.al hb; omega

theorem slot_hdr {st : MallocngState} (hsi : StateInv st) {x : BitVec 64} (hx : SlotAt st x)
    {mb : MetaAreaDesc} (hmb : mb ∈ st.metaAreas) {i : Nat} (hi : i < 24) :
    ¬ InRange x 40 (mb.base + BitVec.ofNat 64 i) := by
  obtain ⟨ma, k, X⟩ := slot_nat hsi hx
  obtain ⟨h2, h3, h4, h5⟩ := ma_nat hsi hmb
  intro hb
  unfold InRange at hb
  rw [toNat_add_ofNat_q837l _ _ (by omega)] at hb
  have := X.eq; have := X.klt
  by_cases hb' : ma.base.toNat = mb.base.toNat
  · omega
  · have := pages_apart X.al h2 hb'; omega

theorem slot_meta {st : MallocngState} (hsi : StateInv st) {x : BitVec 64} (hx : SlotAt st x)
    {a : BitVec 64} (ha : InRange x 40 a) : InMetaArea st a := by
  obtain ⟨ma, k, X⟩ := slot_nat hsi hx
  refine ⟨ma, X.mem, ?_⟩
  unfold InRange at ha ⊢
  have := X.eq; have := X.klt
  omega

/-- A slot's bytes are off the groups' mappings, the live blocks, `others` and the image. -/
theorem slot_off {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    (hsi : StateInv st) (hsep : MSep env st rs) (habs : MAbs st L) {x : BitVec 64}
    (hx : SlotAt st x) {a : BitVec 64} (ha : InRange x 40 a) :
    ¬ InTopGroup st a ∧ ¬ InLive L a ∧ ¬ env.others a ∧ ¬ InImage a := by
  have hm := slot_meta hsi hx ha
  have hreg : InMRegion st rs a := Or.inr (Or.inl hm)
  refine ⟨fun ht => ?_, meta_noLive hsi hsep habs hm, (hsep.1 a hreg).2.2.1, (hsep.1 a hreg).2.2.2⟩
  have h3 := hsep.2.2.1 a ht
  rcases hsep.2.2.2.2.2.1 a hm with h | h
  · exact h3.1 h
  · exact h3.2 h

theorem slot_ne0 {st : MallocngState} (hsi : StateInv st) {x : BitVec 64} (hx : SlotAt st x) :
    65536 + 24 ≤ x.toNat ∧ x.toNat + 40 ≤ 2 ^ 48 := by
  obtain ⟨ma, k, X⟩ := slot_nat hsi hx
  have := X.eq; have := X.klt; have := X.lo; have := X.hi
  omega

/-- A group's `meta` is a carved slot. -/
theorem group_slotOf {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups) :
    SlotOf st g.metaAddr := by
  obtain ⟨_, _, h, _⟩ := si_wf hsi g hg
  exact h

theorem group_slot {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups) :
    SlotAt st g.metaAddr := (group_slotOf hsi hg).at hsi

/-- A group's footprint is in a group mapping. -/
theorem group_fp {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {y : Nat} (hy : y < fpLen g) : InTopGroup st (g.groupAddr + BitVec.ofNat 64 y) := by
  have F := gfacts (si_wf hsi g hg)
  have hyN : (g.groupAddr + BitVec.ofNat 64 y).toNat = g.groupAddr.toNat + y :=
    toNat_add_ofNat_q837l _ _ (by have := F.bound; omega)
  have hfp : InFp g (g.groupAddr + BitVec.ofNat 64 y) := by
    unfold InFp InRange; rw [hyN]; omega
  exact fp_top hsi _ g hg (Nat.lt_succ_self _) hfp

/-! ## The free ring without its head -/

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_C
/-!
# q812 `__malloc_alloc_meta` (Brief R): what the call keeps

The bytes `__malloc_alloc_meta` changes (`W`) lie off the groups' mappings and live blocks, in the
image only in `__malloc_context`'s first `0x50` bytes and its `brk` word, and off every group's
`meta`. Then the groups, the live blocks, `MAnon`, the `libc` words and the rest of the context
carry over (`keepParts`), and `CtxRep` follows from its mutable words (`ctxRep_mod`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag bytesAt_ag bytesAt_agO bytesAt_agO0 groupRep_ag)

theorem ctxMut_static {a : BitVec 64} (h : CtxMut a) : HeapStatic a := by
  unfold CtxMut at h; unfold HeapStatic
  left
  simp only [InRange, mallocCtxAddr] at h ⊢
  bv_omega

theorem libc_not_mut {a : BitVec 64} (h : InRange libcAddr 0x68 a) : ¬ CtxMut a := by
  unfold CtxMut; simp only [InRange, libcAddr, mallocCtxAddr] at *
  have : (0x1011218#64 + 0x398#64 : BitVec 64).toNat = 0x1011218 + 0x398 := rfl
  rw [this]; have : (0x1010f78#64 : BitVec 64).toNat = 0x1010f78 := rfl
  have : (0x1011218#64 : BitVec 64).toNat = 0x1011218 := rfl
  omega

/-- The parts of `MBody` that only need the groups, live blocks and static words kept. -/
theorem keepParts {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {s₀ s : State} {W : BitVec 64 → Prop} (hsi : StateInv st)
    (hb : MBody env L st rs fl s₀) (hW : WOk env L st W)
    (hag : ∀ a, ¬ W a → Ag s₀.mem s.mem a)
    (hpo : ∀ a, env.others a → s.mem.perm a = s₀.mem.perm a) :
    (∀ g ∈ st.groups, GroupRep s.mem g) ∧ HeapLive env L s ∧ MAnon s st ∧ OthersMapped env s ∧
      s.mem.read8 (libcAddr + 3#64) = 0#8 ∧ readLe s.mem (libcAddr + 48#64) 8 = 4096 := by
  obtain ⟨hrep, hsep, habs, hlive, hstart, x1, x2, x3, x4, x5, x6, l3, l48⟩ := hb
  have himg : ∀ a, InImage a → ¬ CtxMut a → Ag s₀.mem s.mem a := fun a hi hc =>
    hag a (fun hw => hc (hW.img a hw hi))
  have htop : ∀ a, InTopGroup st a → Ag s₀.mem s.mem a := fun a ht =>
    hag a (fun hw => hW.top a hw ht)
  refine ⟨fun g hg => ?_, ⟨hlive.1, fun f hf => ?_⟩, fun g hg hm i hi => ?_, fun a ha => ?_, ?_, ?_⟩
  · have F := gfacts (si_wf hsi g hg)
    exact groupRep_ag F (fun y hy => htop _ (group_fp hsi hg hy))
      (fun y hy => hag _ (hW.gm g hg y hy)) (hrep.2.2.2.1 g hg)
  · refine ⟨(hlive.2 f hf).1, fun a ha => ?_⟩
    obtain ⟨y1, y2, y3⟩ := (hlive.2 f hf).2 a ha
    exact ⟨(hag a (fun hw => hW.live a hw ⟨f, hf, ha⟩)).isRw y1, y2, y3⟩
  · have F := gfacts (si_wf hsi g hg)
    have hfl : fpLen g = g.mapPages * 4096 := by unfold fpLen; simp [hm]
    rw [Q812X3.isAnon_congr (htop _ (group_fp hsi hg (by omega))).2.1]
    exact x1 g hg hm i hi
  · rw [hpo a ha]; exact x2 a ha
  · have hl : InRange libcAddr 0x68 (libcAddr + 3#64) := by
      simp only [InRange, libcAddr]; decide
    rw [(himg _ (libc_image hl) (libc_not_mut hl)).2.2]; exact l3
  · rw [readLe_congr 8 _ (fun j hj => (himg _ (libc_image (libc_in j 48 (by omega)))
      (libc_not_mut (libc_in j 48 (by omega)))).2.2)]
    exact l48

/-- `CtxRep` from its mutable words, the rest of the context kept. -/
theorem ctxRep_mod {m m' : Memory} {st st' : MallocngState} (h : CtxRep m st)
    (hS : AllocMetaSame st st')
    (hag : ∀ a, HeapStatic a → ¬ CtxMut a → Ag m m' a)
    (f0 : U64At m' mallocCtxAddr st'.secret)
    (f8 : U32At m' (mallocCtxAddr + 0x08#64) (BitVec.ofNat 32 st'.initDone))
    (fc : U32At m' (mallocCtxAddr + 0x0c#64) (BitVec.ofNat 32 st'.mmapCounter))
    (f10 : U64At m' (mallocCtxAddr + 0x10#64) (st'.freeMetaRing.headD 0#64))
    (f18 : U64At m' (mallocCtxAddr + 0x18#64) st'.availMeta)
    (f20 : U64At m' (mallocCtxAddr + 0x20#64) (BitVec.ofNat 64 st'.availMetaCount))
    (f28 : U64At m' (mallocCtxAddr + 0x28#64) (BitVec.ofNat 64 st'.availMetaAreas))
    (f30 : U64At m' (mallocCtxAddr + 0x30#64) (BitVec.ofNat 64 st'.metaAllocShift))
    (f38 : U64At m' (mallocCtxAddr + 0x38#64) st'.metaAreaHead)
    (f40 : U64At m' (mallocCtxAddr + 0x40#64) st'.metaAreaTail)
    (f48 : U64At m' (mallocCtxAddr + 0x48#64) st'.availMetaAreaBrk)
    (f398 : U64At m' (mallocCtxAddr + 0x398#64) st'.ctxBrk) :
    CtxRep m' st' := by
  dsimp only [CtxRep] at h ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20⟩ := h
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hS
  have hA : ∀ a, (InRange (mallocCtxAddr + 0x50#64) 0x348 a ∨
      InRange mallocLockAddr 4 a ∨ InRange mallocReplacedAddr 4 a) → Ag m m' a := by
    intro a ha
    refine hag a ?_ ?_
    · simp only [HeapStatic, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr] at ha ⊢
      bv_omega
    · simp only [CtxMut, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr] at ha ⊢
      bv_omega
  have ahm : ∀ sc, activeHeadMeta st' sc = activeHeadMeta st sc := by
    intro sc; unfold activeHeadMeta; rw [e1, e2]
  refine ⟨f0, f8, fc, f10, f18, f20, f28, f30, f38, f40, f48, fun sc hsc => ?_, fun sc hsc => ?_,
    fun i hi => ?_, fun i hi => ?_, ?_, ?_, f398, ?_, ?_⟩
  all_goals first
    | (rw [ahm]; refine bytesAt_ag hA ?_ (c12 sc hsc))
    | (rw [e3]; refine bytesAt_ag hA ?_ (c13 sc hsc))
    | (rw [e4]; refine bytesAt_ag hA ?_ (c14 i hi))
    | (rw [e5]; refine bytesAt_ag hA ?_ (c15 i hi))
    | (rw [e6]; refine bytesAt_ag hA ?_ c16)
    | refine bytesAt_ag hA ?_ c17
    | refine bytesAt_ag hA ?_ c19
    | refine bytesAt_ag hA ?_ c20
  all_goals
    intro j hj
    simp only [len_leBytes64_q837l, len_leBytes32_q837l, List.length_cons, List.length_nil,
      List.length_replicate] at hj
    simp only [InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr]
    bv_omega

/-- A word kept by `Ag` outside `W`. -/
theorem u64_keep {m m' : Memory} {W : BitVec 64 → Prop} (hag : ∀ a, ¬ W a → Ag m m' a)
    {x v : BitVec 64} (hx : ∀ i, i < 8 → ¬ W (x + BitVec.ofNat 64 i)) (h : U64At m x v) :
    U64At m' x v :=
  bytesAt_ag (P := fun a => ¬ W a) hag (fun i hi => hx i (by rw [len_leBytes64_q837l] at hi; exact hi)) h

theorem u32_keep {m m' : Memory} {W : BitVec 64 → Prop} (hag : ∀ a, ¬ W a → Ag m m' a)
    {x : BitVec 64} {v : BitVec 32} (hx : ∀ i, i < 4 → ¬ W (x + BitVec.ofNat 64 i))
    (h : U32At m x v) : U32At m' x v :=
  bytesAt_ag (P := fun a => ¬ W a) hag (fun i hi => hx i (by rw [len_leBytes32_q837l] at hi; exact hi)) h

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_D
/-!
# q812 `__malloc_alloc_meta` (Brief R): the free ring's head handed out (representation)

`popBody`: from the free ring `h :: t`, the head `h` taken off: its neighbours relinked
(`t[0].prev = t.last`, `t.last.next = t[0]`), the context's ring head `t.headD 0`, and `h`'s
`prev`/`next` zeroed. The pure state is `st` with ring `t`, and `h` is in flight.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag bytesAt_ag bytesAt_agO bytesAt_agO0 metaAreaRep_ag )

theorem ctx_in (c k o : Nat) (hc : c + k ≤ 0x3a0) (ho : o < 0x3a0) :
    InRange (mallocCtxAddr + BitVec.ofNat 64 c) k (mallocCtxAddr + BitVec.ofNat 64 o) ↔
      c ≤ o ∧ o < c + k := by
  have e : (mallocCtxAddr : BitVec 64).toNat = 0x1011218 := rfl
  unfold InRange
  rw [toNat_add_ofNat_q837l _ _ (by omega), toNat_add_ofNat_q837l _ _ (by omega), e]
  omega

theorem add0 (x : BitVec 64) : x = x + BitVec.ofNat 64 0 := by simp

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_E
/-!
# q812 `__malloc_alloc_meta` (Brief R): the current page's next slot handed out (representation)

`carveSt`: `avail_meta` moves on by 40 bytes, `avail_meta_count` drops by one, and the
`meta_area` page holding `avail_meta` has one more carved slot. `carveBody`: with the free ring
empty, the stores `ctx.avail_meta`, `ctx.avail_meta_count` and the zeroed `prev`/`next` of the new
slot give `StateInv` and `MBody` of `carveSt st` with the old `avail_meta` in flight.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag bytesAt_ag bytesAt_agO bytesAt_agO0 metaAreaRep_ag )

theorem carveMA_base (P : BitVec 64) (ma : MetaAreaDesc) : (carveMA P ma).base = ma.base := by
  unfold carveMA; split <;> rfl

theorem carveMA_next (P : BitVec 64) (ma : MetaAreaDesc) : (carveMA P ma).next = ma.next := by
  unfold carveMA; split <;> rfl

theorem carveMA_mmap (P : BitVec 64) (ma : MetaAreaDesc) : (carveMA P ma).fromMmap = ma.fromMmap := by
  unfold carveMA; split <;> rfl

theorem carveMA_ge (P : BitVec 64) (ma : MetaAreaDesc) : ma.carvedSlots ≤ (carveMA P ma).carvedSlots := by
  unfold carveMA; split
  · show ma.carvedSlots ≤ ma.carvedSlots + 1; omega
  · exact Nat.le_refl _

theorem metaAreaRep_carve {m : Memory} {sec P : BitVec 64} {ma : MetaAreaDesc}
    (h : MetaAreaRep m sec ma) : MetaAreaRep m sec (carveMA P ma) := by
  unfold carveMA; split
  · exact h
  · exact h

theorem slotOf_carve {st : MallocngState} {x : BitVec 64} (h : SlotOf st x) :
    SlotOf (carveSt st) x := by
  obtain ⟨ma, hma, k, hk, rfl⟩ := h
  exact ⟨carveMA (amPage st) ma, List.mem_map_of_mem hma, k,
    Nat.lt_of_lt_of_le hk (carveMA_ge _ ma), by rw [carveMA_base]⟩

theorem inMetaArea_carve {st : MallocngState} {a : BitVec 64} :
    InMetaArea (carveSt st) a ↔ InMetaArea st a := by
  constructor
  · rintro ⟨ma', hma', h⟩
    obtain ⟨ma, hma, rfl⟩ := List.mem_map.1 hma'
    exact ⟨ma, hma, by rw [carveMA_base] at h; exact h⟩
  · rintro ⟨ma, hma, h⟩
    exact ⟨_, List.mem_map_of_mem hma, by rw [carveMA_base]; exact h⟩

theorem inMRegion_carve {st : MallocngState} {rs : List (BitVec 64 × Nat)} {a : BitVec 64} :
    InMRegion (carveSt st) rs a ↔ InMRegion st rs a := by
  unfold InMRegion
  rw [inMetaArea_carve]; rfl

theorem groupWf_tr {st st' : MallocngState} {g : GroupDesc} (hgr : st'.groups = st.groups)
    (hn1 : st'.nextGroupId = st.nextGroupId) (hn2 : st'.nextAllocId = st.nextAllocId)
    (hs : ∀ x, SlotOf st x → SlotOf st' x) (h : GroupWf st g) : GroupWf st' g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24⟩ := h
  unfold GroupWf
  rw [hgr, hn1, hn2]
  exact ⟨h1, h2, hs _ h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24⟩

theorem amNat {st : MallocngState} (hsi : StateInv st) (hc : 0 < st.availMetaCount) :
    ∃ ma0, AmNat st ma0 := by
  have hsi' := hsi
  obtain ⟨-, -, -, -, -, -, -, i8, -⟩ := hsi'
  obtain ⟨_, h2, h3, h4, ma0, hma, hb, hoff, hcnt⟩ := i8 hc
  have hm := ma_nat hsi hma
  unfold META_AREA_NSLOTS at hcnt
  refine ⟨ma0, ⟨hma, hb, hoff, hcnt, ?_, hm.1, hm.2.1, hm.2.2.1⟩⟩
  have hbN : ma0.base.toNat = st.availMeta.toNat - st.availMeta.toNat % 4096 := by
    rw [hb]; rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt
    have := st.availMeta.isLt; omega
  have := Nat.mod_le st.availMeta.toNat 4096
  omega

theorem am_eq {st : MallocngState} {ma0 : MetaAreaDesc} (A : AmNat st ma0) :
    st.availMeta = ma0.base + BitVec.ofNat 64 (24 + 40 * ma0.carvedSlots) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat_q837l _ _ (by have := A.hi; have := A.cnt; omega), A.eq]; omega

theorem am_slotAt {st : MallocngState} {ma0 : MetaAreaDesc} (A : AmNat st ma0)
    (hc : 0 < st.availMetaCount) : SlotAt st st.availMeta :=
  ⟨ma0, A.mem, ma0.carvedSlots, by have := A.cnt; omega, am_eq A⟩

theorem am_not_slotOf {st : MallocngState} (hsi : StateInv st) {ma0 : MetaAreaDesc}
    (A : AmNat st ma0) : ¬ SlotOf st st.availMeta := by
  rintro ⟨ma, hma, k, hk, e⟩
  have hm := ma_nat hsi hma
  have e' : st.availMeta.toNat = ma.base.toNat + 24 + 40 * k := by
    rw [e, toNat_add_ofNat_q837l _ _ (by omega)]; omega
  have hcnt := A.cnt; have := A.eq; have := A.al
  have hbase : ma.base.toNat = ma0.base.toNat := by
    by_cases hb : ma.base.toNat = ma0.base.toNat
    · exact hb
    · have := pages_apart hm.1 A.al hb; omega
  have hmeq : ma = ma0 := by
    have hnd := (show StateInv st from hsi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h1 : ma.base = ma0.base := BitVec.eq_of_toNat_eq hbase
    exact nodup_map_inj hnd hma A.mem h1
  subst hmeq
  omega

theorem am_ne_slotOf {st : MallocngState} (hsi : StateInv st) {ma0 : MetaAreaDesc}
    (A : AmNat st ma0) {x : BitVec 64} (hx : SlotOf st x) : x ≠ st.availMeta := fun e =>
  am_not_slotOf hsi A (e ▸ hx)

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_F
/-!
# q812 `__malloc_alloc_meta` (Brief R): carving the current page (representation)

`wokGen`: writes to context words, to slots that are not groups' `meta`s and to `others` are
`WOk`. `ctx_notW`: context words off the written ones. `carveBody`: the carve step.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag bytesAt_ag bytesAt_agO bytesAt_agO0 metaAreaRep_ag )

theorem wokGen {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {s₀ : State} (hsi : StateInv st) (hsep : MSep env st rs) (habs : MAbs st L)
    (hlive : HeapLive env L s₀) {W : BitVec 64 → Prop} (X : BitVec 64 → Prop)
    (hX : ∀ x, X x → SlotAt st x) (hXg : ∀ x, X x → ∀ g ∈ st.groups, g.metaAddr ≠ x)
    (hW : ∀ a, W a → CtxMut a ∨ (∃ x, X x ∧ InRange x 40 a) ∨ env.others a) :
    WOk env L st W := by
  have regI : ∀ a, InMRegion st rs a → ¬ env.others a ∧ ¬ InImage a := fun a ha =>
    ⟨(hsep.1 a ha).2.2.1, (hsep.1 a ha).2.2.2⟩
  have hcI : ∀ a, CtxMut a → InImage a := fun a h => heapStatic_image (ctxMut_static h)
  refine ⟨fun a ha ht => ?_, fun a ha hl => ?_, fun a ha hi => ?_, fun g hg y hy hw => ?_⟩
  · have hreg := regI a (Or.inl ht)
    rcases hW a ha with h | ⟨x, hx, hxa⟩ | h
    · exact hreg.2 (hcI a h)
    · exact (slot_off hsi hsep habs (hX x hx) hxa).1 ht
    · exact hreg.1 h
  · have hl' := (hlive.2 _ hl.choose_spec.1).2 a hl.choose_spec.2
    rcases hW a ha with h | ⟨x, hx, hxa⟩ | h
    · exact hl'.2.2 (hcI a h)
    · exact (slot_off hsi hsep habs (hX x hx) hxa).2.1 hl
    · exact hl'.2.1 h
  · rcases hW a ha with h | ⟨x, hx, hxa⟩ | h
    · exact h
    · exact absurd hi (slot_off hsi hsep habs (hX x hx) hxa).2.2.2
    · exact absurd hi (env.others_offImage a h)
  · have hgs := group_slot hsi hg
    have hga : InRange g.metaAddr 40 (g.metaAddr + BitVec.ofNat 64 y) :=
      inRange_add_q837l (by have := slot_ne0 hsi hgs; omega) hy
    rcases hW _ hw with h | ⟨x, hx, hxa⟩ | h
    · exact (slot_off hsi hsep habs hgs hga).2.2.2 (hcI _ h)
    · exact slot_sep hsi hgs (hX x hx) (hXg x hx g hg) hga hxa
    · exact (slot_off hsi hsep habs hgs hga).2.2.1 h

theorem ctx_notW {W : BitVec 64 → Prop} {c0 n0 : Nat}
    (hW : ∀ a, W a → InRange (mallocCtxAddr + BitVec.ofNat 64 c0) n0 a ∨ ¬ InImage a)
    (hc0 : c0 + n0 ≤ 0x3a0) (o i : Nat) (hoi : o + i < 0x3a0) (hd : o + i < c0 ∨ c0 + n0 ≤ o + i) :
    ¬ W (mallocCtxAddr + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  intro hw
  rcases hW _ hw with h | h
  · rw [add_ofNat_add_q837l] at h
    have := (ctx_in c0 n0 (o + i) hc0 hoi).1 h
    omega
  · exact h (ctx_image_q837l (ctx_word_q837l o i hoi))

/-- Context words off `[c0, c0 + n0)` are kept. -/
theorem ctx_keep64 {m m' : Memory} {W : BitVec 64 → Prop} (hag : ∀ a, ¬ W a → Ag m m' a)
    {c0 n0 : Nat} (hW : ∀ a, W a → InRange (mallocCtxAddr + BitVec.ofNat 64 c0) n0 a ∨ ¬ InImage a)
    (hc0 : c0 + n0 ≤ 0x3a0) (o : Nat) (ho : o + 8 ≤ 0x3a0) (hd : o + 8 ≤ c0 ∨ c0 + n0 ≤ o)
    {v : BitVec 64} (h : U64At m (mallocCtxAddr + BitVec.ofNat 64 o) v) :
    U64At m' (mallocCtxAddr + BitVec.ofNat 64 o) v :=
  u64_keep hag (fun i hi => ctx_notW hW hc0 o i (by omega) (by omega)) h

theorem ctx_keep32 {m m' : Memory} {W : BitVec 64 → Prop} (hag : ∀ a, ¬ W a → Ag m m' a)
    {c0 n0 : Nat} (hW : ∀ a, W a → InRange (mallocCtxAddr + BitVec.ofNat 64 c0) n0 a ∨ ¬ InImage a)
    (hc0 : c0 + n0 ≤ 0x3a0) (o : Nat) (ho : o + 4 ≤ 0x3a0) (hd : o + 4 ≤ c0 ∨ c0 + n0 ≤ o)
    {v : BitVec 32} (h : U32At m (mallocCtxAddr + BitVec.ofNat 64 o) v) :
    U32At m' (mallocCtxAddr + BitVec.ofNat 64 o) v :=
  u32_keep hag (fun i hi => ctx_notW hW hc0 o i (by omega) (by omega)) h

theorem ctx_static_keep {m m' : Memory} {W : BitVec 64 → Prop} (hag : ∀ a, ¬ W a → Ag m m' a)
    (hW : ∀ a, W a → CtxMut a ∨ ¬ InImage a) :
    ∀ a, HeapStatic a → ¬ CtxMut a → Ag m m' a := fun a hs hm => hag a fun hw => by
  rcases hW a hw with h | h
  · exact hm h
  · exact h (heapStatic_image hs)

theorem ctx0 (v : BitVec 64) {m : Memory}
    (h : U64At m (mallocCtxAddr + BitVec.ofNat 64 0) v) : U64At m mallocCtxAddr v := by
  rwa [← add0] at h

theorem ctx0' {v : BitVec 64} {m : Memory}
    (h : U64At m mallocCtxAddr v) : U64At m (mallocCtxAddr + BitVec.ofNat 64 0) v := by
  rwa [← add0]

theorem filter_carve (P : BitVec 64) : ∀ l : List MetaAreaDesc,
    ((l.map (carveMA P)).filter MetaAreaDesc.fromMmap).length =
      (l.filter MetaAreaDesc.fromMmap).length
  | [] => rfl
  | ma :: l => by
    simp only [List.map_cons, List.filter_cons, carveMA_mmap]
    split <;> simp [filter_carve P l]

theorem cs_am (st : MallocngState) : (carveSt st).availMeta = st.availMeta + BitVec.ofNat 64 40 :=
  rfl
theorem cs_cnt (st : MallocngState) : (carveSt st).availMetaCount = st.availMetaCount - 1 := rfl
theorem cs_ring (st : MallocngState) : (carveSt st).freeMetaRing = st.freeMetaRing := rfl
theorem cs_ma (st : MallocngState) :
    (carveSt st).metaAreas = st.metaAreas.map (carveMA (amPage st)) := rfl

theorem carveBody {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {s₀ s : State}
    (hsi : StateInv st) (hb : MBody env L st rs fl s₀) (hring : st.freeMetaRing = [])
    (hc : 0 < st.availMetaCount) (hos : s.os = s₀.os)
    (hpv : ∀ a, s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a)
    (hrd : ∀ a, ¬ CarveW st.availMeta a → ¬ env.others a → s.mem.read8 a = s₀.mem.read8 a)
    (f18 : U64At s.mem (mallocCtxAddr + 0x18#64) (st.availMeta + BitVec.ofNat 64 40))
    (f20 : U64At s.mem (mallocCtxAddr + 0x20#64) (BitVec.ofNat 64 (st.availMetaCount - 1))) :
    StateInv (carveSt st) ∧ MBody env L (carveSt st) rs (fl ++ [st.availMeta]) s := by
  obtain ⟨hrep, hsep, habs, hlive, hstart, x1, x2, x3, x4, x5, x6, l3, l48⟩ := hb
  have hb0 : MBody env L st rs fl s₀ :=
    ⟨hrep, hsep, habs, hlive, hstart, x1, x2, x3, x4, x5, x6, l3, l48⟩
  obtain ⟨hctx, hmas, hfree, hgroups, hav, hbrk, hbs⟩ := hrep
  obtain ⟨ma0, A⟩ := amNat hsi hc
  have hamS := am_slotAt A hc
  have hsi0 := hsi
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19,
    i20, i21, i22, i23, i24, i25, i26, i27, i28⟩ := hsi0
  have hinit : st.initDone ≠ 0 := fun h0 => by rw [(i7 h0).2.1] at hc; exact Nat.lt_irrefl _ hc
  have hamg : ∀ g ∈ st.groups, g.metaAddr ≠ st.availMeta := fun g hg =>
    am_ne_slotOf hsi A (group_slotOf hsi hg)
  let W : BitVec 64 → Prop := fun a => CarveW st.availMeta a ∨ env.others a
  have hag : ∀ a, ¬ W a → Ag s₀.mem s.mem a := fun a ha =>
    ⟨(hpv a).1, (hpv a).2, hrd a (fun h' => ha (Or.inl h')) (fun h' => ha (Or.inr h'))⟩
  have hamb := slot_ne0 hsi hamS
  have hW3 : ∀ a, W a → CtxMut a ∨ (∃ x, x = st.availMeta ∧ InRange x 40 a) ∨ env.others a := by
    intro a ha
    rcases ha with (h | h) | h
    · left; unfold CtxMut; left
      have e : (mallocCtxAddr + 0x18#64 : BitVec 64).toNat = 0x1011218 + 0x18 := rfl
      have e' : (mallocCtxAddr : BitVec 64).toNat = 0x1011218 := rfl
      unfold InRange at h ⊢; rw [e] at h; rw [e']; omega
    · right; left; exact ⟨_, rfl, by unfold InRange at h ⊢; omega⟩
    · right; right; exact h
  have hWok : WOk env L st W := wokGen hsi hsep habs hlive (fun x => x = st.availMeta)
    (fun x hx => hx ▸ hamS) (fun x hx g hg => hx ▸ hamg g hg) hW3
  have hpo : ∀ a, env.others a → s.mem.perm a = s₀.mem.perm a := fun a _ => (hpv a).1
  obtain ⟨kg, klive, kanon, koth, kl3, kl48⟩ := keepParts hsi hb0 hWok hag hpo
  have hWc : ∀ a, W a → InRange (mallocCtxAddr + BitVec.ofNat 64 0x18) 16 a ∨ ¬ InImage a := by
    intro a ha
    rcases ha with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (slot_off hsi hsep habs hamS (by unfold InRange at h ⊢; omega)).2.2.2
    · exact Or.inr (env.others_offImage a h)
  have hctx0 := hctx
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, -⟩ := hctx
  have hctx' : CtxRep s.mem (carveSt st) := by
    refine ctxRep_mod (st := st) hctx0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (ctx_static_keep hag (fun a ha => by
        rcases hW3 a ha with h | ⟨x, hx, hxa⟩ | h
        · exact Or.inl h
        · subst hx; exact Or.inr (slot_off hsi hsep habs hamS hxa).2.2.2
        · exact Or.inr (env.others_offImage a h)))
      (ctx0 _ (ctx_keep64 hag hWc (by omega) 0 (by omega) (by omega) (ctx0' c1)))
      (ctx_keep32 hag hWc (by omega) 8 (by omega) (by omega) c2)
      (ctx_keep32 hag hWc (by omega) 0xc (by omega) (by omega) c3)
      (ctx_keep64 hag hWc (by omega) 0x10 (by omega) (by omega) c4) f18 f20
      (ctx_keep64 hag hWc (by omega) 0x28 (by omega) (by omega) c7)
      (ctx_keep64 hag hWc (by omega) 0x30 (by omega) (by omega) c8)
      (ctx_keep64 hag hWc (by omega) 0x38 (by omega) (by omega) c9)
      (ctx_keep64 hag hWc (by omega) 0x40 (by omega) (by omega) c10)
      (ctx_keep64 hag hWc (by omega) 0x48 (by omega) (by omega) c11)
      (ctx_keep64 hag hWc (by omega) 0x398 (by omega) (by omega)
        hctx0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have regI : ∀ a, InMRegion st rs a → ¬ env.others a ∧ ¬ InImage a := fun a ha =>
    ⟨(hsep.1 a ha).2.2.1, (hsep.1 a ha).2.2.2⟩
  have hmas' : ∀ ma ∈ (carveSt st).metaAreas, MetaAreaRep s.mem (carveSt st).secret ma := by
    intro ma' hma'
    obtain ⟨ma, hma, rfl⟩ := List.mem_map.1 hma'
    refine metaAreaRep_carve (metaAreaRep_ag hsi hma (fun y _ => hpv _)
      (fun y hy => hag _ fun hw => ?_) (hmas ma hma))
    have hm := inMeta_of hsi hma (show y < 4096 by omega)
    have hreg := regI _ (Or.inr (Or.inl hm))
    rcases hW3 _ hw with h | ⟨x, hx, hxa⟩ | h
    · exact hreg.2 (heapStatic_image (ctxMut_static h))
    · subst hx; exact slot_hdr hsi hamS hma hy hxa
    · exact hreg.1 h
  -- the pure state
  have hq := Nat.div_add_mod ma0.base.toNat 4096
  have hAeq := A.eq; have hAc := A.cnt; have hAal := A.al; have hAhi := A.hi
  have hsi' : StateInv (carveSt st) := by
    refine ⟨i1, by unfold META_AREA_NSLOTS at i2 ⊢; show st.availMetaCount - 1 ≤ 101; omega,
      i3, i4, i5, i6, fun h0 => absurd h0 hinit, fun hc1 => ?_, i9, i10, i11, ?_, ?_, i14, ?_, ?_,
      ?_, ?_, i19, fun m hm => absurd hm (by rw [cs_ring, hring]; simp), i21, i22,
      fun m hm => absurd hm (by rw [cs_ring, hring]; simp),
      fun g hg => groupWf_tr (st := st) (st' := carveSt st) rfl rfl rfl (fun x hx => slotOf_carve hx)
        (i24 g hg), i25, i26, i27,
      ?_⟩
    · -- the new `avail_meta`
      have hc1' : 0 < st.availMetaCount - 1 := hc1
      have e40 : (st.availMeta + BitVec.ofNat 64 40).toNat = st.availMeta.toNat + 40 :=
        toNat_add_ofNat_q837l _ _ (by omega)
      rw [cs_am, cs_cnt]
      rw [cs_cnt] at hc1
      have hmod : (st.availMeta.toNat + 40) % 4096 = 24 + 40 * (ma0.carvedSlots + 1) := by omega
      have h8 : (st.availMeta.toNat + 40) % 8 = 0 := by omega
      have hpg : st.availMeta.toNat + 40 - (st.availMeta.toNat + 40) % 4096 = ma0.base.toNat := by
        omega
      refine ⟨fun e => by rw [e] at e40; simp at e40, by rw [e40]; exact h8,
        by rw [e40, hmod]; omega, by rw [e40, hmod]; omega,
        carveMA (amPage st) ma0, by rw [cs_ma]; exact List.mem_map_of_mem A.mem, ?_, ?_, ?_⟩
      · rw [carveMA_base, e40, hpg, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · unfold carveMA; rw [if_pos A.base]; show 24 + 40 * (ma0.carvedSlots + 1) = _
        rw [e40, hmod]
      · unfold carveMA; rw [if_pos A.base]; show ma0.carvedSlots + 1 + (st.availMetaCount - 1) = _
        unfold META_AREA_NSLOTS; omega
    · show st.brkCur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * (st.metaAreas.map _).length
      rw [List.length_map]; exact i12
    · intro h0
      obtain ⟨y1, y2, y3⟩ := i13 h0
      exact ⟨by show st.metaAreas.map _ = []; rw [y1]; rfl, y2, y3⟩
    · show st.metaAreas.map _ = [] ↔ _
      rw [List.map_eq_nil_iff]; exact i15
    · intro ma' hl
      have hl' : (st.metaAreas.map (carveMA (amPage st))).getLast? = some ma' := hl
      rw [List.getLast?_map] at hl'
      obtain ⟨ma, hma, rfl⟩ := Option.map_eq_some_iff.1 hl'
      rw [carveMA_base, carveMA_next]; exact i16 ma hma
    · show ((st.metaAreas.map (carveMA (amPage st))).map MetaAreaDesc.base).Nodup
      rw [List.map_map]
      have : (MetaAreaDesc.base ∘ carveMA (amPage st)) = MetaAreaDesc.base :=
        funext fun ma => carveMA_base _ ma
      rw [this]; exact i17
    · intro ma' hma'
      obtain ⟨ma, hma, rfl⟩ := List.mem_map.1 hma'
      obtain ⟨y1, y2, y3, y4, y5⟩ := i18 ma hma
      rw [carveMA_base]
      refine ⟨y1, y2, y3, y4, ?_⟩
      unfold carveMA; split
      · rename_i hbe
        have : ma = ma0 := nodup_map_inj i17 hma A.mem (hbe.trans A.base.symm)
        subst this
        show ma.carvedSlots + 1 ≤ META_AREA_NSLOTS
        unfold META_AREA_NSLOTS; omega
      · exact y5
    · obtain ⟨j1, j2, j3, j4⟩ := i28
      refine ⟨fun hs => ?_, j2, j3, j4⟩
      show _ ≤ ((st.metaAreas.map (carveMA (amPage st))).filter MetaAreaDesc.fromMmap).length + _
      rw [filter_carve]; exact j1 hs
  refine ⟨hsi', ⟨hctx', hmas', fun i hi => absurd hi (by
      show ¬ i < st.freeMetaRing.length; rw [hring]; simp), kg,
    fun i hi => by rw [(hpv _).1]; exact hav i hi, by rw [hos]; exact hbrk, by rw [hos]; exact hbs⟩,
    ?_, habs, klive, fun h0 => absurd h0 hinit, kanon, koth, x3,
    fun a ha => by rw [(hpv a).1]; exact x4 a ha, ?_, ?_, kl3, kl48⟩
  · obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hsep
    exact ⟨fun a ha => m1 a (inMRegion_carve.1 ha), m2, m3, m4, m5,
      fun a ha => m6 a (inMetaArea_carve.1 ha), m7, m8⟩
  · show 101 * (st.metaAreas.map _).length = st.groups.length + st.freeMetaRing.length +
      (st.availMetaCount - 1) + (fl ++ [st.availMeta]).length
    rw [List.length_map, List.length_append]
    simp only [List.length_cons, List.length_nil]
    omega
  · obtain ⟨f1, f2⟩ := x6
    have hfl : st.availMeta ∉ fl := fun hm => am_not_slotOf hsi A (f2 _ hm).1
    refine ⟨List.nodup_append.2 ⟨f1, by simp, ?_⟩, fun m hm => ?_⟩
    · intro a ha b hb e
      simp only [List.mem_singleton] at hb
      subst hb; subst e; exact hfl ha
    · rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨y1, y2, y3⟩ := f2 m hm
        exact ⟨slotOf_carve y1, y2, y3⟩
      · simp only [List.mem_singleton] at hm
        subst hm
        refine ⟨⟨carveMA (amPage st) ma0, List.mem_map_of_mem A.mem, ma0.carvedSlots, ?_, ?_⟩,
          by show _ ∉ st.freeMetaRing; rw [hring]; simp,
          fun hm => hamg _ (List.mem_map.1 hm).choose_spec.1 (List.mem_map.1 hm).choose_spec.2⟩
        · unfold carveMA; rw [if_pos A.base]; show ma0.carvedSlots < ma0.carvedSlots + 1; omega
        · rw [carveMA_base]; exact am_eq A

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_G
/-!
# q812 `__malloc_alloc_meta` (Brief R): the prologue, `0x100bb2c`–`0x100bb44`

`stp x29, x30, [sp, #-0x50]!; mov x29, sp; stp x19, x20, [sp, #0x10]; adrp x20, ctx; add x0,
x20, #0x218; ldr w0, [x0, #8]; cbz w0` — the frame, then `init_done` read: on to `0x100bb48`
(initialized) or `0x100bb88` (the first call's initialization). Also a pair store through a
general register (`sStpG`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag sLd sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-! ## A pair store through a register -/

theorem x_stpG (u : State) (rt1 rt2 : Reg) (addr : AddrMode) (ea : BitVec 64)
    (hal : checkAddrSPAligned u addr = true) (hea : evalAddrMode u addr = (ea, none))
    (hw1 : Q772.RwN u.mem ea 8) (hw2 : Q772.RwN u.mem (ea + 8#64) 8) :
    execInstPure (.stp .W64 rt1 rt2 addr) u =
      { u with
        mem := (u.mem.write64 ea (u.readReg64 rt1)).write64 (ea + 8#64) (u.readReg64 rt2)
        pc := u.pc + 4#64 } := by
  simp only [execInstPure, execStp, hal, hea, MemWidth.bytes, Q772.canWrite_rw hw1,
    Q772.canWrite_rw hw2, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
    Mem.writeSized, CpuState.setMem, CpuState.advancePC]

theorem e_stpG (u u' : State) (rt1 rt2 : Reg) (addr : AddrMode) (ea : BitVec 64)
    (hd : u.dit = true) (hal : checkAddrSPAligned u addr = true) (hea : (evalAddrMode u addr).1 = ea)
    (hw1 : Q772.RwN u.mem ea 8) (hw2 : Q772.RwN u.mem (ea + 8#64) 8) :
    instEffects u u' (.stp .W64 rt1 rt2 addr) = [.memWrite ea 8, .memWrite (ea + 8#64) 8] := by
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase, hal, hea, pairMemWidth,
    MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2, Bool.not_true,
    Bool.false_eq_true, if_false, Bool.and_self]

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- `stp rt1, rt2, [addr]` of `x1 b`, `x2 b` at `ea`. -/
theorem sStpG (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (o : Nat) (rt1 rt2 : Reg)
    (addr : AddrMode) (ea : BitVec 64) (x1 x2 : Bool → BitVec 64)
    (hdec : decode (Q772.word o) = some (.stp .W64 rt1 rt2 addr))
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw1 : ∀ b, Q772.RwN (m b) ea 8) (hw2 : ∀ b, Q772.RwN (m b) (ea + 8#64) 8)
    (hv1 : ∀ b, (S b).readReg64 rt1 = x1 b) (hv2 : ∀ b, (S b).readReg64 rt2 = x2 b)
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) (X + 4#64) SP (((m b).write64 ea (x1 b)).write64 (ea + 8#64) (x2 b))
        (v b) (ps b) (O b)) → TR k s T Q)
    (hal : ∀ u : State, checkAddrSPAligned u addr = true := by intro; rfl)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have r1 : ∀ b, Q772.RwN (S b).mem ea 8 := fun b => by rw [(hS b).mem]; exact hw1 b
  have r2 : ∀ b, Q772.RwN (S b).mem (ea + 8#64) 8 := fun b => by rw [(hS b).mem]; exact hw2 b
  refine stM hS hlt o _ (X + 4#64) SP (fun b => ((m b).write64 ea (x1 b)).write64 (ea + 8#64) (x2 b))
    [.memWrite ea 8, .memWrite (ea + 8#64) 8] hdec (fun b => ?_) (fun b => ?_)
    (Q772.clean_write2 _ _ _ _) (fun b => ?_) h ha ho h4 hpv (fun e => by cases e)
  · rw [x_stpG (S b) rt1 rt2 addr ea (hal _) (hea b) (r1 b) (r2 b), hv1 b, hv2 b, (hS b).mem,
      (hS b).pc, ← (hS b).sp]
  · exact e_stpG _ _ rt1 rt2 addr ea (hS b).dit (hal _) (by rw [hea b]) (r1 b) (r2 b)
  · exact Q772.code_write64_q837l _ (Q772.code_write64_q837l _ (hS b).code (hw1 b))
      (Q772.rwN_write64_q837l _ _ (hw2 b))

end

/-! ## The frame -/

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem AC.win (c : AC env p s) (b : Bool) {a : BitVec 64} (h : Win (s false).sp 0x50 a) :
    stackBelow p.stackLo (s b).sp a := by
  have h1 := (c.stk_q837l false).1; unfold allocMetaStack at h1
  unfold Win at h; unfold stackBelow; rw [c.sp b]; omega

theorem AC.winOth (c : AC env p s) (b : Bool) {a : BitVec 64} (h : Win (s false).sp 0x50 a) :
    env.others a := (c.sec b).2.2 a (c.win b h)

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_H
/-!
# q812 `__malloc_alloc_meta` (Brief R): the return, `0x100bda4`–`0x100bdb4`, and the stop of a
path without system calls

* `retRun`: `stp xzr, xzr, [x19]; mov x0, x19; ldp x19, x20, [sp, #0x10];
  ldp x29, x30, [sp], #0x50; ret`;
* `finNS`: `QA` at the return of a path that only wrote the frame and bytes `HW` of the
  allocator's footprint, with no system call.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag sLd sSt_q837l ML)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-! ## Memory helpers -/

theorem ML.w64 {A : BitVec 64 → Prop} {m₁ m₂ : Memory} (h : ML A m₁ m₂) (x v : BitVec 64) :
    ML A (m₁.write64 x v) (m₂.write64 x v) := by
  unfold Mem.write64
  exact (((((((h.w8 _ _).w8 _ _).w8 _ _).w8 _ _).w8 _ _).w8 _ _).w8 _ _).w8 _ _

theorem ML.w32 {A : BitVec 64 → Prop} {m₁ m₂ : Memory} (h : ML A m₁ m₂) (x : BitVec 64)
    (v : BitVec 32) : ML A (m₁.write32 x v) (m₂.write32 x v) := Q812CF4.ML.w32 h x v

/-- A word kept by a write of a word apart from it. -/
theorem u64_wa {m : Memory} {a x v : BitVec 64} (w : BitVec 64) (ha : Q772.RwN m a 8)
    (hof : a.toNat + 8 ≤ 2 ^ 64) (hd : ∀ i, i < 8 → ¬ InRange a 8 (x + BitVec.ofNat 64 i))
    (h : U64At m x v) : U64At (m.write64 a w) x v :=
  bytesAt_wrote (Q772.Wrote.w64_q837l (A := InRange a 8) w (fun i hi => inRange_add_q837l hof hi) ha)
    (fun i hi => hd i (by rw [len_leBytes64_q837l] at hi; exact hi)) h

/-! ## The return -/

/-- `0x100bda4`–`0x100bdb4`: the zeroed `prev`/`next` of the slot `A = x19`, the restores and the
return to `Y`. -/
theorem retRun {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {B SP Y A : BitVec 64} {m : Bool → Memory} {u : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) 0x100bda4#64 B (m b) (u b) (ps b) (O b))
    (hB : B + 0x50#64 = SP) (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hsp : ∀ b, (s b).sp = SP)
    (hal : B.toNat % 16 = 0) (hra : ∀ b, 0x100bdb4#64 ≠ (s b).regs.read 30)
    (hA : ∀ b, u b 19#5 = A) (hwA : ∀ b, Q772.RwN (m b) A 8) (hwA8 : ∀ b, Q772.RwN (m b) (A + 8#64) 8)
    (hr : ∀ b o, o + 8 ≤ 0x50 → Q772.RwN (m b) (B + BitVec.ofNat 64 o) 8)
    (hY : ∀ b, (((m b).write64 A 0#64).write64 (A + 8#64) 0#64).read64 (B + 8#64) = Y)
    (H : ∀ T : Bool → State, (∀ b, SV (E b) (T b) Y SP (((m b).write64 A 0#64).write64 (A + 8#64) 0#64)
      (upd (upd (upd (upd (upd (u b) 0#5 A) 19#5
        ((((m b).write64 A 0#64).write64 (A + 8#64) 0#64).read64 (B + 0x10#64))) 20#5
        ((((m b).write64 A 0#64).write64 (A + 8#64) 0#64).read64 (B + 0x10#64 + 8#64))) 29#5
        ((((m b).write64 A 0#64).write64 (A + 8#64) 0#64).read64 B)) 30#5 Y) none (O b)) →
      TR k s T Q) :
    TR k s S Q := by
  refine sStpG hS hlt 0xada4 .xzr .xzr (.Offset (.gpr 19#5) 0#64) A (fun _ => 0#64) (fun _ => 0#64)
    rfl (fun b => by simp [(hS b).regs, hA b]) hwA hwA8 (fun b => by simp) (fun b => by simp)
    (fun T hT => ?_)
  have hT' : ∀ b, SV (E b) (T b) 0x100bda8#64 B (((m b).write64 A 0#64).write64 (A + 8#64) 0#64)
      (u b) (ps b) (O b) := fun b => (hT b).cast_q837l rfl rfl rfl (fun _ => rfl)
  clear hT
  refine stR_q837l hT' hlt 0xada8 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0)
    0x100bdac#64 0 (fun _ => A) rfl (fun b => by simp [(hT' b).regs, (hT' b).pc, hA b])
    (fun T hT => ?_)
  clear hT'
  have hr' : ∀ b o, o + 8 ≤ 0x50 →
      Q772.RwN (((m b).write64 A 0#64).write64 (A + 8#64) 0#64) (B + BitVec.ofNat 64 o) 8 :=
    fun b o ho => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (hr b o ho))
  have e18 : B + 0x10#64 + 8#64 = B + BitVec.ofNat 64 0x18 := by bv_omega
  refine stLdp hT hlt hal 0xadac 19 20 0x10#64 0x100bdb0#64 rfl (fun b => hr' b 0x10 (by omega))
    (fun b => by rw [e18]; exact hr' b 0x18 (by omega)) (fun T hT' => ?_)
  clear hT
  refine stLdpPost hT' hlt hal 0xadb0 0x50#64 0x100bdb4#64 rfl
    (fun b => by simpa using hr' b 0 (by omega)) (fun b => hr' b 8 (by omega)) (fun T hT => ?_)
  clear hT'
  rw [hB] at hT
  have hle : ∀ b, SP.toNat ≤ (s b).sp.toNat := fun b => by rw [hsp b]; exact Nat.le_refl _
  refine Q812CF4.gst0 hT hle hra 0xadb4 (.ret (.gpr 30#5)) [] (fun b => { T b with pc := Y }) rfl
    (fun b => by rw [x_ret, (hT b).regs]; simp [upd, hY b])
    (fun b => Q812W2.e_nil _ _ _ (hT b).dit rfl rfl) Q772.clean_nil (H _ (fun b => ?_))
  have h := hT b
  refine ⟨rfl, h.sp, h.mem, fun j => ?_, fun _ hp => (by cases hp), h.vregs, h.status, h.dit, h.tp,
    h.fpsr, h.excl, h.os, h.code⟩
  show (T b).regs.read j = _
  rw [h.regs j]
  unfold upd
  by_cases hj : j = 30#5 <;> simp [hj, hY b]

/-! ## The stop of a path without system calls -/

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem rw_frozen {m : Memory} {a : BitVec 64} (h : IsRw m a) {q : Perm} (hq : m.perm a = some q) :
    q.frozen = false := by
  rw [h.1] at hq; cases hq; rfl

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_I
/-!
# q812 `__malloc_alloc_meta` (Brief R): the frame's memory, the slots' bytes, and the stop of the
free-ring pop

* `fM_wrote`, `keepF64`: the prologue's frame only writes the 80 bytes below `sp`;
* `slotByte`: the bytes of a carved or ready `meta` slot that is not in flight are read-write,
  off the image and `others`, and in the call's footprint;
* `popFin`: `QA` at the return of the pop, from the final memory's words.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

/-- The bytes of a `meta_area` page are read-write. -/
theorem meta_rw {m : Memory} {st : MallocngState}
    (h : ∀ ma ∈ st.metaAreas, MetaAreaRep m st.secret ma) {a : BitVec 64}
    (ha : InMetaArea st a) : IsRw m a := by
  obtain ⟨ma, hma, hr⟩ := ha
  have := (h ma hma).1 (a.toNat - ma.base.toNat) (by unfold InRange at hr; omega)
  have e : ma.base + BitVec.ofNat 64 (a.toNat - ma.base.toNat) = a := by
    apply BitVec.eq_of_toNat_eq
    unfold InRange at hr
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := a.isLt
    rw [Nat.mod_eq_of_lt (show a.toNat - ma.base.toNat < 2 ^ 64 by omega)]
    rw [show ma.base.toNat + (a.toNat - ma.base.toNat) = a.toNat by omega]
    exact Nat.mod_eq_of_lt a.isLt
  rwa [e] at this

theorem ctx_byte_fp {a : BitVec 64} (h : CtxMut a) : HeapStatic a ∧ InImage a :=
  ⟨ctxMut_static h, heapStatic_image (ctxMut_static h)⟩

/-! ## The stop of the pop -/

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_J
/-!
# q812 `__malloc_alloc_meta` (Brief R): word bookkeeping and the registers at the return

* slot and context words: their bytes, their writability, and when two of them are apart;
* `frameRd`: the frame read back through writes off `others`;
* `retRegs`: the callee-saved registers at the return.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML)

/-! ## Words -/

theorem ctx_of8 {c0 : Nat} (hc : c0 + 8 ≤ 0x3a0) :
    (mallocCtxAddr + BitVec.ofNat 64 c0).toNat + 8 ≤ 2 ^ 64 := by
  have e : (mallocCtxAddr : BitVec 64).toNat = 0x1011218 := rfl
  rw [toNat_add_ofNat_q837l _ _ (by omega), e]; omega

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem fB_ret (SP : BitVec 64) : fB SP + 0x50#64 = SP := by
  unfold fB
  rw [BitVec.add_assoc, show (0xffffffffffffffb0#64 : BitVec 64) + 0x50#64 = 0#64 by decide,
    BitVec.add_zero]

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_K
/-!
# q812 `__malloc_alloc_meta` (Brief R): the free-ring pop, `0x100bb48`–`0x100bb84`, `0x100bc08`

`x19 = ctx.free_meta_head` (nonzero), `x0 = x19->next`; one entry (`next == x19`): the head
cleared; more: `prev->next = next; next->prev = prev`, `ctx.free_meta_head = next`; then the
return (`retRun`) and the stop (`popFin`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML sLd sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem in16 {x : BitVec 64} (hx : x.toNat + 16 ≤ 2 ^ 64) {i : Nat} (hi : i < 8) :
    InRange x 16 (x + 8#64 + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [show x + 8#64 + BitVec.ofNat 64 i = x + BitVec.ofNat 64 (8 + i) by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp]
  rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_L
/-!
# q812 `__malloc_alloc_meta` (Brief R): the pop of the free ring's only entry

`next == x19` (`b.eq` taken): `ctx.free_meta_head = 0` (`0x100bc08`), then the return and `QA`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML sLd sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

/-- A return that meets `QA` ends the run. -/
theorem doneA {k : State → State} {T : Bool → State} {M : Bool → Memory}
    {r : Bool → BitVec 5 → BitVec 64} {O : Bool → LinuxOsState}
    (hT : ∀ b, SV (s b) (T b) ((s b).regs.read 30) (s b).sp (M b) (r b) none (O b))
    (hq : QA env p s T) : TR k s T (QA env p s) :=
  Arm64Ct.treach_done (fun b => Or.inl (Or.inl ⟨(hT b).status, (hT b).pc, (hT b).sp⟩)) hq

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_N
/-!
# q812 `__malloc_alloc_meta` (Brief R): the free ring empty, and the current page's next slot

* `emptyPre`: `0x100bb48`–`0x100bd8c` with the free ring empty: `x19 = 0`, `x0 = avail_meta_count`,
  on to the carve (`0x100bd90`) or, with no slot ready, the slow path (`0x100bc10`);
* `tailRun`: `0x100bd98`–`0x100bda0`, `ctx.avail_meta = x19 + 40`, `ctx.avail_meta_count = x0`;
* `carveFin`, `carveRun`: the carve's stop and run.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML sLd sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem ofNat_sub1 (n : Nat) (h : 0 < n) (h2 : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]

theorem ctx20 : mallocCtxAddr + 0x18#64 + 8#64 = mallocCtxAddr + 0x20#64 := by decide

/-- `0x100bd98`–`0x100bda0`: `x20 = ctx`, `x1 = x19 + 40`, `stp x1, x0, [x20, #0x18]`. -/
theorem tailRun {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP A C : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) 0x100bd98#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (h19 : ∀ b, v b 19#5 = A) (h0 : ∀ b, v b 0#5 = C) (h20 : ∀ b, v b 20#5 = 0x1011000#64)
    (hw : ∀ b, Q772.RwN (m b) (mallocCtxAddr + 0x18#64) 8)
    (hw' : ∀ b, Q772.RwN (m b) (mallocCtxAddr + 0x20#64) 8)
    (H : ∀ T : Bool → State, (∀ b, SV (E b) (T b) 0x100bda4#64 SP
      (((m b).write64 (mallocCtxAddr + 0x18#64) (A + 40#64)).write64 (mallocCtxAddr + 0x20#64) C)
      (upd (upd (v b) 20#5 0x1011218#64) 1#5 (A + 40#64)) (ps b) (O b)) → TR k s T Q) :
    TR k s S Q := by
  refine stR_q837l hS hlt 0xad98 (.addSubImm .W64 .ADD (.gpr 20#5) (.gpr 20#5) 0x218#12 false)
    0x100bd9c#64 20 (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hS b).regs, (hS b).pc, h20 b]; simp) (fun T hT => ?_)
  refine stR_q837l hT hlt 0xad9c (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 19#5) 0x28#12 false)
    0x100bda0#64 1 (fun _ => A + 40#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hT b).regs, (hT b).pc]; simp [h19 b]) (fun T hT' => ?_)
  clear hT
  refine sStpG hT' hlt 0xada0 (.gpr 1#5) (.gpr 0#5) (.Offset (.gpr 20#5) 0x18#64)
    (mallocCtxAddr + 0x18#64) (fun _ => A + 40#64) (fun _ => C) rfl
    (fun b => by simp [(hT' b).regs, mallocCtxAddr]) hw (fun b => by rw [ctx20]; exact hw' b)
    (fun b => by simp [(hT' b).regs]) (fun b => by simp [(hT' b).regs, h0 b]) (fun T hT => ?_)
  exact H T (fun b => (hT b).cast_q837l rfl rfl (by rw [ctx20]) (fun _ => rfl))

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_O
/-!
# q812 `__malloc_alloc_meta` (Brief R): the carve run, `0x100bd90`–`0x100bdb4`

`x19 = ctx.avail_meta`, `x0 = avail_meta_count - 1`, the tail stores (`tailRun`), the return and
`QA` (`carveFin`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML sLd sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- Two context words apart. -/
theorem cc_ap {c1 c2 : Nat} (h1 : c1 + 8 ≤ 0x3a0) (h2 : c2 + 8 ≤ 0x3a0)
    (h : c1 + 8 ≤ c2 ∨ c2 + 8 ≤ c1) :
    ∀ i, i < 8 → ¬ InRange (mallocCtxAddr + BitVec.ofNat 64 c2) 8
      (mallocCtxAddr + BitVec.ofNat 64 c1 + BitVec.ofNat 64 i) := by
  intro i hi ha
  rw [add_ofNat_add_q837l, ctx_in c2 8 (c1 + i) (by omega) (by omega)] at ha
  omega

theorem ctx20_in {i : Nat} (hi : i < 8) :
    InRange (mallocCtxAddr + 0x18#64) 16 (mallocCtxAddr + 0x20#64 + BitVec.ofNat 64 i) := by
  rw [add_ofNat_add_q837l]
  exact (ctx_in 0x18 16 (0x20 + i) (by omega) (by omega)).2 (by omega)

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_Q
/-!
# q812 `__malloc_alloc_meta` (Brief R): a new `meta_area` page (the pure state)

`npSt st a`: the pure state `st` with a fresh `meta_area` page at `a.P` appended (no slot carved
yet, `avail_meta = P + 24`, `avail_meta_count = 101`), the old last page linked to it, and the
reservation / program-break words of `a`. List facts about `npAreas`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

theorem nil_or_concat {α : Type} (l : List α) : l = [] ∨ ∃ d z, l = d ++ [z] := by
  rcases List.eq_nil_or_concat l with h | ⟨d, z, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨d, z, by rw [h, List.concat_eq_append]⟩

theorem npAreas_nil (P : BitVec 64) (mm : Bool) : npAreas P mm [] = [newMA P mm] := rfl

theorem npAreas_concat (P : BitVec 64) (mm : Bool) (d : List MetaAreaDesc) (z : MetaAreaDesc) :
    npAreas P mm (d ++ [z]) = d ++ [setNext P z, newMA P mm] := by
  unfold npAreas
  rw [List.getLast?_concat, List.dropLast_concat]

theorem npAreas_base (P : BitVec 64) (mm : Bool) (l : List MetaAreaDesc) :
    (npAreas P mm l).map MetaAreaDesc.base = l.map MetaAreaDesc.base ++ [P] := by
  rcases nil_or_concat l with rfl | ⟨d, z, rfl⟩
  · rfl
  · rw [npAreas_concat]; simp [setNext, newMA]

theorem npAreas_len (P : BitVec 64) (mm : Bool) (l : List MetaAreaDesc) :
    (npAreas P mm l).length = l.length + 1 := by
  have := congrArg List.length (npAreas_base P mm l)
  simpa using this

theorem npAreas_last (P : BitVec 64) (mm : Bool) (l : List MetaAreaDesc) :
    (npAreas P mm l).getLast? = some (newMA P mm) := by
  rcases nil_or_concat l with rfl | ⟨d, z, rfl⟩
  · rfl
  · rw [npAreas_concat]
    rw [show d ++ [setNext P z, newMA P mm] = (d ++ [setNext P z]) ++ [newMA P mm] by simp]
    exact List.getLast?_concat

theorem npAreas_ne (P : BitVec 64) (mm : Bool) (l : List MetaAreaDesc) : npAreas P mm l ≠ [] := by
  intro h
  have := npAreas_len P mm l
  rw [h] at this; simp at this

theorem npAreas_filter (P : BitVec 64) (mm : Bool) (l : List MetaAreaDesc) :
    ((npAreas P mm l).filter MetaAreaDesc.fromMmap).length =
      (l.filter MetaAreaDesc.fromMmap).length + (if mm then 1 else 0) := by
  rcases nil_or_concat l with rfl | ⟨d, z, rfl⟩
  · cases mm <;> rfl
  · rw [npAreas_concat]
    simp only [List.filter_append, List.length_append]
    cases mm <;> cases hz : z.fromMmap <;> simp [List.filter, setNext, newMA, hz]

/-- The members of the new list. -/
theorem npAreas_mem {P : BitVec 64} {mm : Bool} {l : List MetaAreaDesc} {x : MetaAreaDesc}
    (hx : x ∈ npAreas P mm l) :
    x = newMA P mm ∨ ∃ y ∈ l, x.base = y.base ∧ x.carvedSlots = y.carvedSlots ∧
      x.fromMmap = y.fromMmap ∧ (x.next = y.next ∨ (l.getLast? = some y ∧ x.next = P)) := by
  rcases nil_or_concat l with rfl | ⟨d, z, rfl⟩
  · rw [npAreas_nil, List.mem_singleton] at hx; exact Or.inl hx
  · rw [npAreas_concat] at hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact Or.inr ⟨x, by simp [hx], rfl, rfl, rfl, Or.inl rfl⟩
    · exact Or.inr ⟨z, by simp, rfl, rfl, rfl, Or.inr ⟨List.getLast?_concat, rfl⟩⟩
    · exact Or.inl rfl

/-- Every old page is still there, with its base and carved slots. -/
theorem npAreas_old {P : BitVec 64} {mm : Bool} {l : List MetaAreaDesc} {y : MetaAreaDesc}
    (hy : y ∈ l) : ∃ x ∈ npAreas P mm l, x.base = y.base ∧ x.carvedSlots = y.carvedSlots := by
  rcases nil_or_concat l with rfl | ⟨d, z, rfl⟩
  · cases hy
  · rw [npAreas_concat]
    rcases List.mem_append.1 hy with hy | hy
    · exact ⟨y, by simp [hy], rfl, rfl⟩
    · rw [List.mem_singleton] at hy; subst hy
      exact ⟨setNext P y, by simp, rfl, rfl⟩

theorem np_slotOf {st : MallocngState} {a : NPArgs} {x : BitVec 64} (h : SlotOf st x) :
    SlotOf (npSt st a) x := by
  obtain ⟨ma, hma, k, hk, rfl⟩ := h
  obtain ⟨x, hx, e1, e2⟩ := npAreas_old (P := a.P) (mm := a.mm) hma
  exact ⟨x, hx, k, by rw [e2]; exact hk, by rw [e1]⟩

theorem mPhys_np (st : MallocngState) (a : NPArgs) : mPhys (npSt st a) = mPhys st + 4096 := by
  unfold mPhys
  show 4096 * (npAreas a.P a.mm st.metaAreas).length + (st.groups.map GroupDesc.physBytes).sum = _
  rw [npAreas_len]; rw [Nat.mul_succ]; omega

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_R
/-!
# q812 `__malloc_alloc_meta` (Brief R): a new `meta_area` page (the representation)

`NPH`: what a path of the slow path leaves in memory and the OS state before the carve: bytes
changed outside the new mappings `NR` only in the context's mutable words, the old last page's
`next` word and `others`; the new page read-write with its `check` word and `nslots`; the
context's words for `npSt st a`; and the path's own facts about regions (`MSep`,
`AvailInReserve`, `RegionsMapped`, the `PROT_NONE` pages, the program break).
`npBody`: then `StateInv` and `MBody` hold for `npSt st a`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812CF4 (Ag bytesAt_ag bytesAt_agO bytesAt_agO0)

theorem inRange_off {B x : BitVec 64} {n : Nat} (h : InRange B n x) :
    x = B + BitVec.ofNat 64 (x.toNat - B.toNat) ∧ x.toNat - B.toNat < n := by
  unfold InRange at h
  refine ⟨?_, by omega⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := x.isLt
  rw [Nat.mod_eq_of_lt (show x.toNat - B.toNat < 2 ^ 64 by omega),
    show B.toNat + (x.toNat - B.toNat) = x.toNat by omega]
  exact (Nat.mod_eq_of_lt x.isLt).symm

/-- The `next` word of the last page is in the last page's header. -/
theorem tailW_meta {st : MallocngState} (hsi : StateInv st) {x : BitVec 64} (h : TailW st x) :
    ∃ z ∈ st.metaAreas, z.base = st.metaAreaTail ∧ InRange z.base 4096 x := by
  obtain ⟨ht, hr⟩ := h
  have hiff := hsi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlast := hsi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hne : st.metaAreas ≠ [] := fun h => ht (hiff.1 h)
  obtain ⟨z, hz⟩ : ∃ z, st.metaAreas.getLast? = some z := by
    cases h : st.metaAreas.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 h) hne
    | some z => exact ⟨z, rfl⟩
  have hzm := List.mem_of_getLast? hz
  have hb := (hlast z hz).1
  refine ⟨z, hzm, hb, ?_⟩
  have := ma_nat hsi hzm
  rw [hb]; rw [← hb] at hr
  unfold InRange at hr ⊢
  rw [← hb]
  rw [toNat_add_ofNat_q837l _ _ (by omega)] at hr
  omega

/-- A header byte of a page off the tail's `next` word. -/
theorem tailW_apart {st : MallocngState} (hsi : StateInv st) {ma : MetaAreaDesc}
    (hma : ma ∈ st.metaAreas) {j : Nat} (hj : j < 4096)
    (h : ma.base ≠ st.metaAreaTail ∨ j < 8 ∨ 16 ≤ j) :
    ¬ TailW st (ma.base + BitVec.ofNat 64 j) := by
  intro hw
  have ht := hw.1
  obtain ⟨z, hz, hzb, -⟩ := tailW_meta hsi hw
  have hr := hw.2
  have m1 := ma_nat hsi hma
  have m2 := ma_nat hsi hz
  rw [← hzb] at hr
  unfold InRange at hr
  rw [toNat_add_ofNat_q837l _ _ (by omega), toNat_add_ofNat_q837l _ _ (by omega)] at hr
  by_cases e : ma.base = z.base
  · rcases h with h | h | h
    · exact h (e.trans hzb)
    · rw [e] at hr; omega
    · rw [e] at hr; omega
  · have hne : ma.base.toNat ≠ z.base.toNat := fun h' => e (BitVec.eq_of_toNat_eq h')
    have := pages_apart m1.1 m2.1 hne
    omega

section
variable {env : HeapEnv} {L : Live} {st : MallocngState} {rs rs' : List (BitVec 64 × Nat)}
  {fl : List (BitVec 64)} {s₀ s : State} {a : NPArgs} {NR : BitVec 64 → Prop}

theorem np_ne0 (H : NPH env L st rs' a s₀ s NR) : a.P ≠ 0#64 := by
  intro e; have := H.pLo; rw [e] at this; simp at this

theorem np_am (H : NPH env L st rs' a s₀ s NR) :
    (a.P + 0x18#64).toNat = a.P.toNat + 24 := by
  have := H.pHi
  rw [BitVec.toNat_add]
  have : (0x18#64 : BitVec 64).toNat = 24 := rfl
  rw [this]; exact Nat.mod_eq_of_lt (by omega)

/-- The new page's representation. -/
theorem npBody (hsi : StateInv st) (hb : MBody env L st rs fl s₀)
    (hring : st.freeMetaRing = []) (hc0 : st.availMetaCount = 0) (hinit : st.initDone = 1)
    (H : NPH env L st rs' a s₀ s NR) :
    StateInv (npSt st a) ∧ MBody env L (npSt st a) rs' fl s := by
  obtain ⟨hrep, hsep, habs, hlive, hstart, x1, x2, x3, x4, x5, x6, l3, l48⟩ := hb
  have hb0 : MBody env L st rs fl s₀ :=
    ⟨hrep, hsep, habs, hlive, hstart, x1, x2, x3, x4, x5, x6, l3, l48⟩
  obtain ⟨hctx, hmas, hfree, hgroups, hav, hbrk, hbs⟩ := hrep
  have hsi0 := hsi
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19,
    i20, i21, i22, i23, i24, i25, i26, i27, i28⟩ := hsi0
  have regI : ∀ x, InMRegion st rs x → ¬ env.others x ∧ ¬ InImage x := fun x hx =>
    ⟨(hsep.1 x hx).2.2.1, (hsep.1 x hx).2.2.2⟩
  have nrO : ∀ x, NR x → ¬ env.others x ∧ ¬ InImage x := fun x h =>
    ⟨(H.sep.1 x (H.nreg x h)).2.2.1, (H.sep.1 x (H.nreg x h)).2.2.2⟩
  have nrRw : ∀ x, NR x → ¬ IsRw s₀.mem x := fun x h hr => H.nrw x h hr.1
  have metaTop : ∀ x, InMetaArea st x → ¬ InTopGroup st x := fun x hm ht => by
    rcases hsep.2.2.2.2.2.1 x hm with h | h
    · exact (hsep.2.2.1 x ht).1 h
    · exact (hsep.2.2.1 x ht).2 h
  let W : BitVec 64 → Prop := fun x => NR x ∨ CtxMut x ∨ TailW st x ∨ env.others x
  have hag : ∀ x, ¬ W x → Ag s₀.mem s.mem x := fun x hx =>
    ⟨(H.pv x (fun h => hx (Or.inl h))).1, (H.pv x (fun h => hx (Or.inl h))).2,
      H.rd x (fun h => hx (Or.inl h)) (fun h => hx (Or.inr (Or.inl h)))
        (fun h => hx (Or.inr (Or.inr (Or.inl h)))) (fun h => hx (Or.inr (Or.inr (Or.inr h))))⟩
  have hcI : ∀ x, CtxMut x → InImage x := fun x h => heapStatic_image (ctxMut_static h)
  have twM : ∀ x, TailW st x → InMetaArea st x := fun x h => by
    obtain ⟨z, hz, -, hr⟩ := tailW_meta hsi h
    exact ⟨z, hz, hr⟩
  have hWok : WOk env L st W := by
    refine ⟨fun x hw ht => ?_, fun x hw hl => ?_, fun x hw hi => ?_, fun g hg y hy hw => ?_⟩
    · rcases hw with h | h | h | h
      · exact nrRw x h (top_rw_q837l hgroups ht)
      · exact (regI x (Or.inl ht)).2 (hcI x h)
      · exact metaTop x (twM x h) ht
      · exact (regI x (Or.inl ht)).1 h
    · have hl' := (hlive.2 _ hl.choose_spec.1).2 x hl.choose_spec.2
      rcases hw with h | h | h | h
      · exact nrRw x h hl'.1
      · exact hl'.2.2 (hcI x h)
      · exact metaTop x (twM x h) (live_top hsi habs hl)
      · exact hl'.2.1 h
    · rcases hw with h | h | h | h
      · exact absurd hi (nrO x h).2
      · exact h
      · exact absurd hi (regI x (Or.inr (Or.inl (twM x h)))).2
      · exact absurd hi (env.others_offImage x h)
    · have hgs := group_slot hsi hg
      have hga : InRange g.metaAddr 40 (g.metaAddr + BitVec.ofNat 64 y) :=
        inRange_add_q837l (by have := slot_ne0 hsi hgs; omega) hy
      have hoff := slot_off hsi hsep habs hgs hga
      rcases hw with h | h | h | h
      · exact nrRw _ h (meta_rw hmas (slot_meta hsi hgs hga))
      · exact hoff.2.2.2 (hcI _ h)
      · obtain ⟨z, hz, hzb, hr⟩ := tailW_meta hsi h
        have h' := h
        obtain ⟨ht, hr2⟩ := h'
        rw [← hzb] at hr2
        have hsh := slot_hdr hsi hgs hz (i := (g.metaAddr + BitVec.ofNat 64 y).toNat - z.base.toNat)
          (by have := ma_nat hsi hz; unfold InRange at hr2
              rw [toNat_add_ofNat_q837l _ _ (by omega)] at hr2; omega)
        rw [← (inRange_off hr).1] at hsh
        exact hsh hga
      · exact hoff.2.2.1 h
  have hpo : ∀ x, env.others x → s.mem.perm x = s₀.mem.perm x := fun x hx =>
    (H.pv x (fun h => (nrO x h).1 hx)).1
  obtain ⟨kg, klive, kanon, koth, kl3, kl48⟩ := keepParts hsi hb0 hWok hag hpo
  -- the context
  have hctx' : CtxRep s.mem (npSt st a) := by
    refine ctxRep_mod (st := st) hctx ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun x hs hm => hag x ?_) H.f0 H.f8 H.fc
      (by show U64At _ _ (st.freeMetaRing.headD 0#64); rw [hring]; exact H.f10)
      H.f18 H.f20 H.f28 H.f30 H.f38 H.f40 H.f48 H.f398
    have hi := heapStatic_image hs
    rintro (h | h | h | h)
    · exact (nrO x h).2 hi
    · exact hm h
    · exact (regI x (Or.inr (Or.inl (twM x h)))).2 hi
    · exact env.others_offImage x h hi
  -- the old pages
  have oldAg : ∀ y ∈ st.metaAreas, ∀ j, j < 4096 →
      (y.base ≠ st.metaAreaTail ∨ j < 8 ∨ 16 ≤ j) → Ag s₀.mem s.mem (y.base + BitVec.ofNat 64 j) := by
    intro y hy j hj hd
    have hm := inMeta_of hsi hy hj
    refine hag _ ?_
    rintro (h | h | h | h)
    · exact nrRw _ h (meta_rw hmas hm)
    · exact (regI _ (Or.inr (Or.inl hm))).2 (hcI _ h)
    · exact tailW_apart hsi hy hj hd h
    · exact (regI _ (Or.inr (Or.inl hm))).1 h
  have oldPV : ∀ y ∈ st.metaAreas, ∀ j, j < 4096 →
      s.mem.perm (y.base + BitVec.ofNat 64 j) = s₀.mem.perm (y.base + BitVec.ofNat 64 j) ∧
      s.mem.vmMeta (y.base + BitVec.ofNat 64 j) = s₀.mem.vmMeta (y.base + BitVec.ofNat 64 j) := by
    intro y hy j hj
    exact H.pv _ (fun h => nrRw _ h (meta_rw hmas (inMeta_of hsi hy hj)))
  have hPnot : a.P ∉ st.metaAreas.map MetaAreaDesc.base := by
    intro hm
    obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
    have := (hmas y hy).1 0 (by omega)
    rw [e, ← add0] at this
    exact H.pfr 0 (by omega) (by rw [← add0]; exact this.1)
  have hlast := npAreas_last a.P a.mm st.metaAreas
  have hnewm : newMA a.P a.mm ∈ npAreas a.P a.mm st.metaAreas := List.mem_of_getLast? hlast
  have hmas' : ∀ ma ∈ (npSt st a).metaAreas, MetaAreaRep s.mem (npSt st a).secret ma := by
    intro x hx
    rcases npAreas_mem hx with rfl | ⟨y, hy, e1, e2, e3, e4⟩
    · exact ⟨H.prw, H.psec, fun h => absurd rfl h, H.p101⟩
    · obtain ⟨r1, r2, r3, r4⟩ := hmas y hy
      have hyn := ma_nat hsi hy
      refine ⟨fun i hi => ?_, ?_, ?_, ?_⟩
      · rw [e1]; exact Q772.isRw_congr_q837l (oldPV y hy i hi) (r1 i hi)
      · rw [e1]
        exact bytesAt_agO0 _ (fun j hj => oldAg y hy j (by omega) (Or.inr (Or.inl hj)))
          (fun i hi => by rw [len_leBytes64_q837l] at hi; exact hi) r2
      · intro hn
        rw [e1]
        rcases e4 with e4 | ⟨hl, e4⟩
        · by_cases hbt : y.base = st.metaAreaTail
          · exfalso
            have ht0 : st.metaAreaTail ≠ 0#64 := by
              rw [← hbt]; intro h; have := hyn.2.1; rw [h] at this; simp at this
            obtain ⟨z, hz⟩ : ∃ z, st.metaAreas.getLast? = some z := by
              cases hzz : st.metaAreas.getLast? with
              | none => exact absurd (List.getLast?_eq_none_iff.1 hzz) (fun h => ht0 (i15.1 h))
              | some z => exact ⟨z, rfl⟩
            have hzm := List.mem_of_getLast? hz
            have hz1 := i16 z hz
            have : y = z := nodup_map_inj i17 hy hzm (hbt.trans hz1.1.symm)
            subst this
            exact hn (by rw [e4]; exact hz1.2)
          · rw [e4] at hn ⊢
            have r3' : BytesAt s₀.mem (y.base + BitVec.ofNat 64 8) (leBytes64 y.next) := r3 hn
            exact bytesAt_agO (Q := fun j => j < 4096) _ (fun j hj => oldAg y hy j hj (Or.inl hbt)) 8
              (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) r3'
        · rw [e4]
          have hz1 := i16 y hl
          rw [hz1.1]
          have ht0 : st.metaAreaTail ≠ 0#64 := by
            rw [← hz1.1]; intro h; have := hyn.2.1; rw [h] at this; simp at this
          exact H.tnext ht0
      · rw [e1]
        have r4' : BytesAt s₀.mem (y.base + BitVec.ofNat 64 16) (leBytes32 101#32) := r4
        exact bytesAt_agO (Q := fun j => j < 4096 ∧ 16 ≤ j) _
          (fun j hj => oldAg y hy j hj.1 (Or.inr (Or.inr hj.2))) 16
          (fun i hi => ⟨by rw [len_leBytes32_q837l] at hi; omega, by omega⟩) r4'
  have hP := np_am H
  have hPal := H.pAl
  have hPlo := H.pLo
  have hPhi := H.pHi
  have hsi' : StateInv (npSt st a) := by
    refine ⟨i1, by show 101 ≤ META_AREA_NSLOTS; decide, i3, i4, i5, i6,
      fun h0 => absurd (hinit.symm.trans h0) (by decide), fun _ => ?_, H.si1, i10, H.si2,
      by
        show a.bcur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * (npAreas a.P a.mm st.metaAreas).length
        rw [npAreas_len]; exact H.si3,
      fun h => absurd h H.si4, fun h => H.si5 h.2, ?_, ?_, ?_, ?_, i19,
      fun m hm => absurd hm (by show m ∉ st.freeMetaRing; rw [hring]; simp), i21, i22, i23,
      fun g hg => groupWf_tr (st := st) (st' := npSt st a) rfl rfl rfl (fun x hx => np_slotOf hx)
        (i24 g hg), i25, i26, i27, ?_⟩
    · dsimp only [npSt]
      refine ⟨fun e => ?_, by rw [hP]; omega, by rw [hP]; omega, by rw [hP]; omega,
        newMA a.P a.mm, hnewm, ?_, ?_, rfl⟩
      · have := congrArg BitVec.toNat e
        rw [hP] at this; simp at this
      · show a.P = BitVec.ofNat 64 ((a.P + 0x18#64).toNat - (a.P + 0x18#64).toNat % 4096)
        rw [hP, show a.P.toNat + 24 - (a.P.toNat + 24) % 4096 = a.P.toNat by omega,
          BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · show 24 + 40 * 0 = (a.P + 0x18#64).toNat % 4096
        rw [hP]; omega
    · exact ⟨fun h => absurd h (npAreas_ne _ _ _), fun h => absurd h (np_ne0 H)⟩
    · intro ma hl
      have hl' : (npAreas a.P a.mm st.metaAreas).getLast? = some ma := hl
      rw [hlast] at hl'
      cases hl'
      exact ⟨rfl, rfl⟩
    · show ((npAreas a.P a.mm st.metaAreas).map MetaAreaDesc.base).Nodup
      rw [npAreas_base]
      refine List.nodup_append.2 ⟨i17, by simp, ?_⟩
      intro x hx y hy e
      simp only [List.mem_singleton] at hy
      subst hy; subst e; exact hPnot hx
    · intro x hx
      rcases npAreas_mem hx with rfl | ⟨y, hy, e1, e2, e3, e4⟩
      · exact ⟨np_ne0 H, hPal, hPlo, hPhi, Nat.zero_le _⟩
      · obtain ⟨y1, y2, y3, y4, y5⟩ := i18 y hy
        rw [e1, e2]; exact ⟨y1, y2, y3, y4, y5⟩
    · obtain ⟨j1, j2, j3, j4⟩ := i28
      refine ⟨fun hs => ?_, j2, j3, j4⟩
      show _ ≤ ((npAreas a.P a.mm st.metaAreas).filter MetaAreaDesc.fromMmap).length + a.cnt
      rw [npAreas_filter]; exact H.si6 hs
  refine ⟨hsi', ⟨hctx', hmas', fun i hi => absurd hi (by
      show ¬ i < st.freeMetaRing.length; rw [hring]; simp),
      kg, H.pnone, H.brk, H.brkS.trans hbs⟩, H.sep, habs, klive,
    fun h0 => absurd (hinit.symm.trans h0) (by decide),
    kanon, koth, H.air, H.rmap, ?_, ?_, kl3, kl48⟩
  · show 101 * (npAreas a.P a.mm st.metaAreas).length =
      st.groups.length + st.freeMetaRing.length + 101 + fl.length
    rw [npAreas_len]; rw [hc0] at x5; omega
  · obtain ⟨f1, f2⟩ := x6
    exact ⟨f1, fun m hm => ⟨np_slotOf (f2 m hm).1, (f2 m hm).2.1, (f2 m hm).2.2⟩⟩

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_S
/-!
# q812 `__malloc_alloc_meta` (Brief R): the stop of the slow path

`ist st σ`: `st` initialized (`secret := σ`, `initDone := 1`; `st` itself on the paths from an
initialized allocator). `slowFin`: `QA` at the return of a slow path that carved the first slot of
a new `meta_area` page `a.P` (pure state `carveSt (npSt (ist p.st σ) a)`), from the final memory's
relation to the entry memory (bytes changed only in the stack window, the allocator's static data,
the old last page's `next` word and the new mappings `NR`; permissions only in `NR`), the OS state
(the physical budget down by one page, the other fields but `brk` kept) and the path's region
facts.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML)

theorem ist_self {st : MallocngState} (h : st.initDone = 1) : ist st st.secret = st := by
  cases st; simp only [ist] at h ⊢; rw [h]

theorem mPhys_carve (st : MallocngState) : mPhys (carveSt st) = mPhys st := by
  unfold mPhys; rw [cs_ma, List.length_map]; rfl

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem protNone_nf : Perm.protNone.frozen = false := by decide

/-- `QA` at the return of a slow path. -/
theorem slowFin (c : AC env p s) (σ : BitVec 64) (a : NPArgs) (rs' : List (BitVec 64 × Nat))
    {T : Bool → State} {M : Bool → Memory} {r : Bool → BitVec 5 → BitVec 64}
    {O : Bool → LinuxOsState} {NR : BitVec 64 → Prop}
    (hring : p.st.freeMetaRing = []) (hc0 : p.st.availMetaCount = 0)
    (hT : ∀ b, SV (s b) (T b) ((s b).regs.read 30) (s b).sp (M b) (r b) none (O b))
    (hr : ∀ b (j : BitVec 5), 19 ≤ j.toNat → r b j = (s b).regs.read j)
    (hr0 : ∀ b, r b 0#5 = a.P + 0x18#64)
    (hpv : ∀ b x, ¬ NR x → (M b).perm x = (s b).mem.perm x ∧ (M b).vmMeta x = (s b).mem.vmMeta x)
    (hrd : ∀ b x, ¬ (Win (s false).sp 336 x ∨ HeapStatic x ∨ TailW p.st x ∨ NR x) →
      (M b).read8 x = (s b).mem.read8 x)
    (hnreg : ∀ x, NR x → InMRegion (npSt (ist p.st σ) a) rs' x)
    (hnfp : ∀ b x, NR x → ((s b).mem.perm x = none ∧ ¬ InImage x) ∨
      (InMRegion p.st p.rs x ∧ ¬ InLive p.L x ∧ ¬ InFlight p.fl x))
    (hnfz : ∀ b x, NR x → (s b).mem.perm x = none ∨ (s b).mem.perm x = some Perm.protNone)
    (hpe : ∀ x, (M false).perm x = (M true).perm x) (hve : ∀ x, (M false).vmMeta x = (M true).vmMeta x)
    (hML : ∀ x, ¬ (mSecOut p (fun i => i = 0#5) (s false)).mem x →
      (M false).read8 x = (M true).read8 x)
    (hos : Arm64Ct.OsLowEq (O false) (O true))
    (hosf : ∀ b, (O b).brkStart = (s b).os.brkStart ∧ (O b).fs = (s b).os.fs ∧
      (O b).trace = (s b).os.trace ∧ (O b).sigActions = (s b).os.sigActions ∧
      (O b).sigAltStack = (s b).os.sigAltStack ∧ (O b).sigMask = (s b).os.sigMask ∧
      (O b).sigPending = (s b).os.sigPending)
    (hph : ∀ b, (O b).physMemAvail + 4096 = (s b).os.physMemAvail)
    (hgr : ∀ x, InMRegion p.st p.rs x → InMRegion (npSt (ist p.st σ) a) rs' x)
    (hnew : ∀ b x, InMRegion (npSt (ist p.st σ) a) rs' x →
      InMRegion p.st p.rs x ∨ (s b).mem.perm x = none)
    (hmg : ∀ b, MapGrowth (s b).mem (M b) 1 p.B)
    (hanl : ∀ b, AvailNotLazy (T b) (npSt (ist p.st σ) a))
    (hbody : ∀ b, StateInv (carveSt (npSt (ist p.st σ) a)) ∧
      MBody env p.L (carveSt (npSt (ist p.st σ) a)) rs' (p.fl ++ [a.P + 0x18#64]) (T b))
    (hz : ∀ b, U64At (M b) (a.P + 0x18#64) 0#64 ∧ U64At (M b) (a.P + 0x18#64 + 8#64) 0#64) :
    QA env p s T := by
  have hsi := c.si_q837l
  have hsep0 := (c.mb_q837l false).2.1
  let st' := carveSt (npSt (ist p.st σ) a)
  have regC : ∀ x, InMRegion (npSt (ist p.st σ) a) rs' x → ¬ env.others x ∧ ¬ InImage x :=
    fun x hx => by
      have := (hbody false).2.2.1.1 x (inMRegion_carve.2 hx)
      exact ⟨this.2.2.1, this.2.2.2⟩
  have twM : ∀ x, TailW p.st x → InMetaArea p.st x := fun x h => by
    obtain ⟨z, hz, -, hr⟩ := tailW_meta hsi h
    exact ⟨z, hz, hr⟩
  have twI : ∀ x, TailW p.st x → ¬ env.others x ∧ ¬ InImage x := fun x h =>
    ⟨(hsep0.1 x (Or.inr (Or.inl (twM x h)))).2.2.1, (hsep0.1 x (Or.inr (Or.inl (twM x h)))).2.2.2⟩
  have hpv' : ∀ b x, (T b).mem.perm x = (s b).mem.perm x ∨ NR x := fun b x => by
    by_cases h : NR x
    · exact Or.inr h
    · left; rw [(hT b).mem]; exact (hpv b x h).1
  refine finalA c ⟨st', rs', 0, 0⟩ hT hr ((hr0 false).trans (hr0 true).symm)
    (fun b x hx => ?_) (fun b x hx hn q hq => ?_) hpe hve hML hos (fun b => ?_)
  · have hnr : ¬ NR x := fun h => (regC x (hnreg x h)).2 hx
    refine ⟨(hpv b x hnr).1, (hpv b x hnr).2, fun hs => hrd b x ?_⟩
    rintro (h | h | h | h)
    · exact (c.w336Rw_q837l false h).2 hx
    · exact hs h
    · exact (twI x h).2 hx
    · exact hnr h
  · by_cases hw : Win (s false).sp 336 x ∨ HeapStatic x ∨ TailW p.st x ∨ NR x
    · rcases hw with h | h | h | h
      · exact rw_frozen (c.w336Rw_q837l b h).1 hq
      · exact absurd (heapStatic_image h) hx
      · exact rw_frozen (meta_rw (c.mb_q837l b).1.2.1 (twM x h)) hq
      · rcases hnfz b x h with h' | h'
        · rw [h'] at hq; cases hq
        · rw [h'] at hq; cases hq; exact protNone_nf
    · have hnr : ¬ NR x := fun h => hw (Or.inr (Or.inr (Or.inr h)))
      exact absurd ⟨(hpv b x hnr).1, (hpv b x hnr).2, hrd b x hw⟩ hn
  -- the postcondition
  have h := hT b
  have hx0 : (T b).regs.read 0 = a.P + 0x18#64 := (h.regs 0).trans (hr0 b)
  obtain ⟨hsi', hb'⟩ := hbody b
  have hMA := (c.mb_q837l b).2.2.2.2.2.2.2.2.2.1
  have hsome : ∀ x, ((T b).mem.perm x).isSome = true →
      ((s b).mem.perm x).isSome = true ∨ InMRegion st' rs' x := fun x hx => by
    rcases hpv' b x with e | e
    · left; rw [← e]; exact hx
    · right; exact inMRegion_carve.2 (hnreg x e)
  have hGrow : MGrow p.st st' p.rs rs' (p.fl ++ [(T b).regs.read 0]) (s b) (T b) := by
    refine ⟨?_, hsome, fun x hx => inMRegion_carve.2 (hgr x hx), ?_, ?_, ?_, rfl, rfl⟩
    · show (T b).os.physMemAvail + mPhys st' = (s b).os.physMemAvail + mPhys p.st
      rw [h.os, mPhys_carve, mPhys_np, ← hph b]
      have : mPhys (ist p.st σ) = mPhys p.st := rfl
      omega
    · show p.st.metaAreas.length ≤ (carveSt _).metaAreas.length
      rw [cs_ma, List.length_map]
      show p.st.metaAreas.length ≤ (npAreas a.P a.mm p.st.metaAreas).length
      rw [npAreas_len]; omega
    · show (carveSt _).metaAreas.length ≤ p.st.metaAreas.length + 1
      rw [cs_ma, List.length_map]
      show (npAreas a.P a.mm p.st.metaAreas).length ≤ _
      rw [npAreas_len]; exact Nat.le_refl _
    · intro _
      show 101 * p.st.metaAreas.length < (carveSt _).groups.length + (p.fl ++ [_]).length
      show 101 * p.st.metaAreas.length < p.st.groups.length + (p.fl ++ [_]).length
      rw [hMA, hring, hc0, List.length_append]
      simp
  refine ⟨⟨⟨h.status, h.pc, h.sp, fun i h1 h2 => (h.regs i).trans (hr b i h1), fun i _ _ => by
      rw [h.vregs]⟩, fun x hx => ?_, fun x hx => ?_, by rw [h.os]; exact (hosf b).1,
      by rw [h.os]; exact (hosf b).2.1, by rw [h.os]; exact (hosf b).2.2.1,
      by rw [h.os]; exact (hosf b).2.2.2.1, by rw [h.os]; exact (hosf b).2.2.2.2.1,
      by rw [h.os]; exact (hosf b).2.2.2.2.2.1, by rw [h.os]; exact (hosf b).2.2.2.2.2.2⟩,
    hsi', Q812X4.availNotLazy_pure (hanl b) rfl rfl, by rw [hx0]; exact hb', hGrow,
    by rw [h.mem]; simpa [metaShort, hring, hc0] using hmg b,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by rw [hx0, h.mem]; exact (hz b).1,
    by rw [hx0, h.mem]; exact (hz b).2, fun x hx => hnew b x (inMRegion_carve.1 hx)⟩
  · rw [h.mem]
    have hnr : ¬ NR x := fun hn => by
      rcases hnfp b x hn with ⟨h1, h2⟩ | h1
      · exact hx (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
      · exact hx (Or.inl h1)
    refine ⟨(hpv b x hnr).1, (hpv b x hnr).2, hrd b x ?_⟩
    rintro (hw | hw | hw | hw)
    · exact hx (Or.inr (Or.inr (Or.inr (Or.inl (c.win336_q837l b hw)))))
    · exact hx (Or.inr (Or.inl hw))
    · refine hx (Or.inl ⟨Or.inr (Or.inl (twM x hw)), fun hl => ?_, fun hf => ?_⟩)
      · obtain ⟨z, hz, -, hr⟩ := tailW_meta hsi hw
        exact meta_noLive hsi hsep0 (c.mb_q837l false).2.2.1 ⟨z, hz, hr⟩ hl
      · obtain ⟨f, hf, hfa⟩ := hf
        have hfs := ((c.mb_q837l false).2.2.2.2.2.2.2.2.2.2.1.2 f hf).1
        obtain ⟨z, hz, hzb, hr⟩ := tailW_meta hsi hw
        have hfa' := hfa
        obtain ⟨ht0, hr2⟩ := hw
        rw [← hzb] at hr2
        have hsh := slot_hdr hsi (SlotOf.at hsi hfs) hz (i := x.toNat - z.base.toNat)
          (by have := ma_nat hsi hz; unfold InRange at hr2
              rw [toNat_add_ofNat_q837l _ _ (by omega)] at hr2; omega)
        rw [← (inRange_off hr).1] at hsh
        exact hsh hfa'
    · exact hnr hw
  · rw [h.mem]
    exact hpv b x (fun hn => (regC x (hnreg x hn)).1 hx)

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_T
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path's tail, `0x100bdcc`–`0x100bdb4`

`tailA`: `0x100bdcc`–`0x100bdec`: `ctx.avail_meta_area = P + 4096`, `ctx.avail_meta_areas -= 1`,
the old tail's `next` (or `ctx.meta_area_head`) set to `P = x21`. `tailB`: `0x100bdf0`–`0x100be20`:
`ctx.meta_area_tail = P`, the new page's `check` and `nslots`, `x19 = P + 24`, the restores of
`x21`–`x24`, then the carve's tail (`tailRun`) and the return (`retRun`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML sLd sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem x_addi12 (u : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm true) u =
      { u with regs := u.regs.write d (u.regs.read n + BitVec.shiftLeft (BitVec.setWidth 64 imm) 12), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64,
    CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64,
    CpuState.advancePC, hd, hn, Q812W2.addWC_add]

theorem rwN_sub {m : Memory} {P : BitVec 64} {n : Nat} (h : Q772.RwN m P n) (o k : Nat)
    (hk : o + k ≤ n) : Q772.RwN m (P + BitVec.ofNat 64 o) k := fun i hi => by
  rw [add_ofNat_add_q837l]; exact h _ (by omega)

theorem u64_wa32 {m : Memory} {a x v : BitVec 64} (w : BitVec 32) (ha : Q772.RwN m a 4)
    (hof : a.toNat + 4 ≤ 2 ^ 64) (hd : ∀ i, i < 8 → ¬ InRange a 4 (x + BitVec.ofNat 64 i))
    (h : U64At m x v) : U64At (m.write32 a w) x v :=
  bytesAt_wrote (Q772.Wrote.w32 (A := InRange a 4) w (fun i hi => inRange_add_q837l hof hi) ha)
    (fun i hi => hd i (by rw [len_leBytes64_q837l] at hi; exact hi)) h

theorem ctxA (c : Nat) (h : c < 0x3a0) :
    (mallocCtxAddr + BitVec.ofNat 64 c).toNat = 0x1011218 + c := by
  have e : (mallocCtxAddr : BitVec 64).toNat = 0x1011218 := rfl
  rw [toNat_add_ofNat_q837l _ _ (by omega), e]

/-- A range off the image is apart from a context word. -/
theorem off_ctx {P : BitVec 64} {n : Nat} (hP : ∀ y, InRange P n y → ¬ InImage y) {c k : Nat}
    (hc : c + k ≤ 0x3a0) : ∀ i, i < k → ¬ InRange P n (mallocCtxAddr + BitVec.ofNat 64 c +
      BitVec.ofNat 64 i) :=
  fun i hi hr => hP _ hr (ctxB_img_q837l c i (by omega))

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

/-- `0x100bdf0`–`0x100bdb4`. -/
theorem tailB {k : State → State} {Q : (Bool → State) → Prop} {S : Bool → State}
    {B SP Y P σ : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (s b) (S b) 0x100bdf0#64 B (m b) (v b) none (O b))
    (hB : B + 0x50#64 = SP) (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hsp : ∀ b, (s b).sp = SP)
    (hal : B.toNat % 16 = 0) (hra : ∀ b, 0x100bdb4#64 ≠ (s b).regs.read 30)
    (h20 : ∀ b, v b 20#5 = 0x1011000#64) (h21 : ∀ b, v b 21#5 = P)
    (hσ : ∀ b, U64At (m b) mallocCtxAddr σ)
    (r18 : ∀ b, Q772.RwN (m b) (mallocCtxAddr + 0x18#64) 16)
    (r40 : ∀ b, Q772.RwN (m b) (mallocCtxAddr + 0x40#64) 8)
    (rP : ∀ b, Q772.RwN (m b) P 0x28) (hPo : P.toNat + 0x28 ≤ 2 ^ 64)
    (hPc : ∀ y, InRange P 0x28 y → ¬ InImage y)
    (hfw : ∀ b o, o + 8 ≤ 0x50 → Q772.RwN (m b) (B + BitVec.ofNat 64 o) 8)
    (hY : ∀ b, (tMf (tM6 (m b) P σ) P).read64 (B + 8#64) = Y)
    (H : ∀ (T : Bool → State) (r : Bool → BitVec 5 → BitVec 64),
      (∀ b, r b 0#5 = P + 0x18#64) →
      (∀ b, r b 19#5 = (tMf (tM6 (m b) P σ) P).read64 (B + 0x10#64)) →
      (∀ b, r b 20#5 = (tMf (tM6 (m b) P σ) P).read64 (B + 0x10#64 + 8#64)) →
      (∀ b, r b 21#5 = (tM6 (m b) P σ).read64 (B + 0x20#64)) →
      (∀ b, r b 22#5 = (tM6 (m b) P σ).read64 (B + 0x20#64 + 8#64)) →
      (∀ b, r b 23#5 = (tM6 (m b) P σ).read64 (B + 0x30#64)) →
      (∀ b, r b 24#5 = (tM6 (m b) P σ).read64 (B + 0x30#64 + 8#64)) →
      (∀ b, r b 29#5 = (tMf (tM6 (m b) P σ) P).read64 B) → (∀ b, r b 30#5 = Y) →
      (∀ b (j : BitVec 5), 25 ≤ j.toNat → j ≠ 29#5 → j ≠ 30#5 → r b j = v b j) →
      (∀ b, SV (s b) (T b) Y SP (tMf (tM6 (m b) P σ) P) (r b) none (O b)) → TR k s T Q) :
    TR k s S Q := by
  have r20 : ∀ b, Q772.RwN (m b) (mallocCtxAddr + 0x20#64) 8 := fun b => by
    have := rwN_sub (r18 b) 8 8 (by omega)
    rwa [add_ofNat_add_q837l] at this
  -- add x1, x20, #0x218
  refine stR_q837l hS hlt 0xadf0 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 0x218#12 false)
    0x100bdf4#64 1 (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hS b).regs, (hS b).pc, h20 b]; simp) (fun T hT => ?_)
  -- mov w3, #0x65
  refine stR_q837l hT hlt 0xadf4 (.moveWide .W32 .MOVZ (.gpr 3#5) 0x65#16 0) 0x100bdf8#64 3
    (fun _ => 101#64) rfl (fun b => by rw [x_movz32 _ _ _ rfl, (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  -- ldr x2, [x20, #0x218]
  refine sLd hT' hlt 0xadf8 .W64 .X64 2 (.Offset (.gpr 20#5) 0x218#64) mallocCtxAddr
    (fun _ => σ) rfl (fun b => by simp [(hT' b).regs, h20 b, mallocCtxAddr])
    (fun b => (Q812C.u64_read (hσ b)).2) (fun b => by simp [(Q812C.u64_read (hσ b)).1])
    (fun T hT => ?_)
  clear hT'
  -- mov x0, #0x64
  refine stR_q837l hT hlt 0xadfc (.moveWide .W64 .MOVZ (.gpr 0#5) 0x64#16 0) 0x100be00#64 0
    (fun _ => 100#64) rfl (fun b => by rw [x_movz _ _ _ rfl, (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  -- str x21, [x1, #0x40]
  refine sSt_q837l hT' hlt 0xae00 .X64 (.gpr 21#5) (.Offset (.gpr 1#5) 0x40#64) (mallocCtxAddr + 0x40#64)
    (fun _ => P) rfl (fun b => by simp [(hT' b).regs, mallocCtxAddr]) r40
    (fun b => by simp [(hT' b).regs, h21 b])
    (fun b => by simp only [Mem.writeSized]; exact Q772.code_write64_q837l _ (hT' b).code (r40 b))
    (fun T hT => ?_)
  clear hT'
  have rP4 : ∀ b, Q772.RwN ((m b).write64 (mallocCtxAddr + 0x40#64) P) P 8 := fun b =>
    Q772.rwN_write64_q837l _ _ (fun i hi => rP b i (by omega))
  -- str x2, [x21]
  refine sSt_q837l hT hlt 0xae04 .X64 (.gpr 2#5) (.Offset (.gpr 21#5) 0#64) P
    (fun _ => σ) rfl (fun b => by simp [(hT b).regs, h21 b]) rP4
    (fun b => by simp [(hT b).regs])
    (fun b => by simp only [Mem.writeSized]; exact Q772.code_write64_q837l _ (hT b).code (rP4 b))
    (fun T hT' => ?_)
  clear hT
  have hPc' : ∀ y, InRange P 8 y → ¬ InImage y := fun y hy =>
    hPc y (inRange_mono (a := 0) hy (Nat.le_refl _) (by omega))
  have u40 : ∀ b, U64At (((m b).write64 (mallocCtxAddr + 0x40#64) P).write64 P σ)
      (mallocCtxAddr + 0x40#64) P := fun b =>
    u64_wa σ (rP4 b) (by omega) (off_ctx hPc' (c := 0x40) (k := 8) (by omega))
      (u64_w64_q837l (r40 b))
  -- ldr x2, [x1, #0x40]
  refine sLd hT' hlt 0xae08 .W64 .X64 2 (.Offset (.gpr 1#5) 0x40#64) (mallocCtxAddr + 0x40#64)
    (fun _ => P) rfl (fun b => by simp [(hT' b).regs, mallocCtxAddr])
    (fun b => (Q812C.u64_read (u40 b)).2) (fun b => by simp [Mem.writeSized, (Q812C.u64_read (u40 b)).1])
    (fun T hT => ?_)
  clear hT'
  have rP16 : ∀ b, Q772.RwN (((m b).write64 (mallocCtxAddr + 0x40#64) P).write64 P σ)
      (P + 0x10#64) 4 := fun b =>
    Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (rwN_sub (rP b) 0x10 4 (by omega)))
  -- str w3, [x2, #0x10]
  refine sSt_q837l hT hlt 0xae0c .W32 (.gpr 3#5) (.Offset (.gpr 2#5) 0x10#64) (P + 0x10#64)
    (fun _ => 101#64) rfl (fun b => by simp [(hT b).regs]) rP16
    (fun b => by simp [(hT b).regs])
    (fun b => by simp only [Mem.writeSized]; exact Q772.code_write32 _ (hT b).code (rP16 b))
    (fun T hT' => ?_)
  clear hT
  have hM6 : ∀ b, (((m b).write64 (mallocCtxAddr + 0x40#64) P).write64 P σ).writeSized .W32
      (P + 0x10#64) 101#64 = tM6 (m b) P σ := fun b => rfl
  have hT := fun b => (hT' b).cast_q837l rfl rfl (hM6 b) (fun _ => rfl)
  clear hT'
  have u40' : ∀ b, U64At (tM6 (m b) P σ) (mallocCtxAddr + 0x40#64) P := fun b =>
    u64_wa32 _ (rP16 b) (by rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega)
      (fun i hi hr => hPc _ (inRange_mono (a := 0) hr (by rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega)
        (by rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega)) (ctxB_img_q837l 0x40 i (by omega))) (u40 b)
  -- ldr x19, [x1, #0x40]
  refine sLd hT hlt 0xae10 .W64 .X64 19 (.Offset (.gpr 1#5) 0x40#64) (mallocCtxAddr + 0x40#64)
    (fun _ => P) rfl (fun b => by simp [(hT b).regs, mallocCtxAddr])
    (fun b => (Q812C.u64_read (u40' b)).2) (fun b => by simp [(Q812C.u64_read (u40' b)).1])
    (fun T hT' => ?_)
  clear hT
  have W6 : ∀ b, Q772.Wrote (fun y => InRange (mallocCtxAddr + 0x40#64) 8 y ∨ InRange P 0x28 y)
      (m b) (tM6 (m b) P σ) := fun b => by
    have w1 := Q772.Wrote.w64_q837l
      (A := fun y => InRange (mallocCtxAddr + 0x40#64) 8 y ∨ InRange P 0x28 y) (m := m b) P
      (fun i hi => Or.inl (inRange_add_q837l (ctx_of8 (c0 := 0x40) (by omega)) hi)) (r40 b)
    have w2 := w1.trans_q837l (Q772.Wrote.w64_q837l σ (fun i hi => Or.inr (inRange_add_q837l hPo (by omega)))
      (w1.rwN (fun i hi => rP b i (by omega))))
    exact w2.trans_q837l (Q772.Wrote.w32 101#32 (fun i hi => Or.inr (by
      rw [add_ofNat_add_q837l]; exact inRange_add_q837l hPo (by omega))) (w2.rwN (rwN_sub (rP b) 0x10 4 (by omega))))
  have fw6 : ∀ b o, o + 8 ≤ 0x50 → Q772.RwN (tM6 (m b) P σ) (B + BitVec.ofNat 64 o) 8 :=
    fun b o ho => (W6 b).rwN (hfw b o ho)
  -- ldp x21, x22, [sp, #0x20]
  refine stLdp hT' hlt hal 0xae14 21 22 0x20#64 0x100be18#64 rfl (fun b => fw6 b 0x20 (by omega))
    (fun b => by
      rw [show B + 0x20#64 + 8#64 = B + BitVec.ofNat 64 0x28 by rw [add_ofNat_add_q837l]]
      exact fw6 b 0x28 (by omega)) (fun T hT => ?_)
  clear hT'
  -- add x19, x19, #0x18
  refine stR_q837l hT hlt 0xae18 (.addSubImm .W64 .ADD (.gpr 19#5) (.gpr 19#5) 0x18#12 false)
    0x100be1c#64 19 (fun _ => P + 0x18#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hT b).regs, (hT b).pc]; simp) (fun T hT' => ?_)
  clear hT
  -- ldp x23, x24, [sp, #0x30]
  refine stLdp hT' hlt hal 0xae1c 23 24 0x30#64 0x100be20#64 rfl (fun b => fw6 b 0x30 (by omega))
    (fun b => by
      rw [show B + 0x30#64 + 8#64 = B + BitVec.ofNat 64 0x38 by rw [add_ofNat_add_q837l]]
      exact fw6 b 0x38 (by omega)) (fun T hT => ?_)
  clear hT'
  -- b 0x100bd98
  refine stJ_q837l hT hlt 0xae20 (.b 0xffffffffffffff78#64) 0x100bd98#64 rfl
    (fun b => by simp [(hT b).pc]) (fun T hT' => ?_)
  clear hT
  have q18 : ∀ b, Q772.RwN (tM6 (m b) P σ) (mallocCtxAddr + 0x18#64) 8 := fun b =>
    (W6 b).rwN (fun i hi => r18 b i (by omega))
  have q20 : ∀ b, Q772.RwN (tM6 (m b) P σ) (mallocCtxAddr + 0x20#64) 8 := fun b =>
    (W6 b).rwN (r20 b)
  refine tailRun hT' hlt (A := P + 0x18#64) (C := 100#64)
    (fun b => by simp) (fun b => by simp) (fun b => by simp [h20 b]) q18 q20 (fun T hT => ?_)
  clear hT'
  have qA : ∀ b, Q772.RwN (((tM6 (m b) P σ).write64 (mallocCtxAddr + 0x18#64) (P + 0x18#64 + 40#64)).write64
      (mallocCtxAddr + 0x20#64) 100#64) (P + 0x18#64) 8 := fun b =>
    Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ ((W6 b).rwN (rwN_sub (rP b) 0x18 8 (by omega))))
  have qA8 : ∀ b, Q772.RwN (((tM6 (m b) P σ).write64 (mallocCtxAddr + 0x18#64) (P + 0x18#64 + 40#64)).write64
      (mallocCtxAddr + 0x20#64) 100#64) (P + 0x18#64 + 8#64) 8 := fun b => by
    refine Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ ((W6 b).rwN ?_))
    rw [add_ofNat_add_q837l]; exact rwN_sub (rP b) 0x20 8 (by omega)
  refine retRun hT hB hlt hsp hal hra (A := P + 0x18#64) (Y := Y) (fun b => by simp) qA qA8
    (fun b o ho => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (fw6 b o ho))) (fun b => hY b)
    (fun T hT' => ?_)
  refine H T _ (fun b => by simp) (fun b => by simp; rfl) (fun b => by simp; rfl)
    (fun b => by simp) (fun b => by simp) (fun b => by simp) (fun b => by simp)
    (fun b => by simp; rfl) (fun b => by simp) (fun b j h1 h2 h3 => ?_) (fun b => hT' b)
  have n0 : j ≠ 0#5 := fun e => by subst e; simp at h1
  have n1 : j ≠ 1#5 := fun e => by subst e; simp at h1
  have n2 : j ≠ 2#5 := fun e => by subst e; simp at h1
  have n3 : j ≠ 3#5 := fun e => by subst e; simp at h1
  have n19 : j ≠ 19#5 := fun e => by subst e; simp at h1
  have n20 : j ≠ 20#5 := fun e => by subst e; simp at h1
  have n21 : j ≠ 21#5 := fun e => by subst e; simp at h1
  have n22 : j ≠ 22#5 := fun e => by subst e; simp at h1
  have n23 : j ≠ 23#5 := fun e => by subst e; simp at h1
  have n24 : j ≠ 24#5 := fun e => by subst e; simp at h1
  simp [n0, n1, n2, n3, n19, n20, n21, n22, n23, n24, h2, h3]

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_U
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path's tail, `0x100bdcc`–`0x100bdec`

`tailA`: `ctx.avail_meta_area = P + 4096` (`P = x21`), `ctx.avail_meta_areas -= 1`, then the old
tail's `next` (tail `tl ≠ 0`) or `ctx.meta_area_head` (`tl = 0`) set to `P`; on to `0x100bdf0`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML sLd sSt_q837l)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem tailA {k : State → State} {Q : (Bool → State) → Prop} {S : Bool → State}
    {B P W tl : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (s b) (S b) 0x100bdcc#64 B (m b) (v b) none (O b))
    (hlt : ∀ b, B.toNat < (s b).sp.toNat)
    (h20 : ∀ b, v b 20#5 = 0x1011000#64) (h21 : ∀ b, v b 21#5 = P)
    (u28 : ∀ b, U64At (m b) (mallocCtxAddr + 0x28#64) W)
    (u40 : ∀ b, U64At (m b) (mallocCtxAddr + 0x40#64) tl)
    (r38 : ∀ b, Q772.RwN (m b) (mallocCtxAddr + 0x38#64) 0x18)
    (rT : tl ≠ 0#64 → ∀ b, Q772.RwN (m b) (tl + 8#64) 8)
    (H : ∀ (T : Bool → State) (v' : Bool → BitVec 5 → BitVec 64),
      (∀ b (j : BitVec 5), j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → v' b j = v b j) →
      (∀ b, SV (s b) (T b) 0x100bdf0#64 B (tM3 tl (m b) P W) (v' b) none (O b)) → TR k s T Q) :
    TR k s S Q := by
  have r48 : ∀ b, Q772.RwN (m b) (mallocCtxAddr + 0x48#64) 8 := fun b => by
    have := rwN_sub (r38 b) 0x10 8 (by omega)
    rwa [add_ofNat_add_q837l] at this
  have r28 : ∀ b, Q772.RwN (m b) (mallocCtxAddr + 0x28#64) 8 := fun b => u64_rwN_q837l (u28 b)
  -- add x0, x20, #0x218
  refine stR_q837l hS hlt 0xadcc (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5) 0x218#12 false)
    0x100bdd0#64 0 (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hS b).regs, (hS b).pc, h20 b]; simp) (fun T hT => ?_)
  -- add x2, x21, #1, lsl #12
  refine stR_q837l hT hlt 0xadd0 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 21#5) 0x001#12 true)
    0x100bdd4#64 2 (fun _ => P + 4096#64) rfl
    (fun b => by
      rw [x_addi12 _ _ _ _ rfl rfl, (hT b).regs, (hT b).pc]
      simp [h21 b]) (fun T hT' => ?_)
  clear hT
  -- ldr x1, [x0, #0x28]
  refine sLd hT' hlt 0xadd4 .W64 .X64 1 (.Offset (.gpr 0#5) 0x28#64) (mallocCtxAddr + 0x28#64)
    (fun _ => W) rfl (fun b => by simp [(hT' b).regs, mallocCtxAddr])
    (fun b => (Q812C.u64_read (u28 b)).2) (fun b => by simp [(Q812C.u64_read (u28 b)).1])
    (fun T hT => ?_)
  clear hT'
  -- str x2, [x0, #0x48]
  refine sSt_q837l hT hlt 0xadd8 .X64 (.gpr 2#5) (.Offset (.gpr 0#5) 0x48#64) (mallocCtxAddr + 0x48#64)
    (fun _ => P + 4096#64) rfl (fun b => by simp [(hT b).regs, mallocCtxAddr]) r48
    (fun b => by simp [(hT b).regs])
    (fun b => by simp only [Mem.writeSized]; exact Q772.code_write64_q837l _ (hT b).code (r48 b))
    (fun T hT' => ?_)
  clear hT
  have v40 : ∀ b, U64At ((m b).write64 (mallocCtxAddr + 0x48#64) (P + 4096#64))
      (mallocCtxAddr + 0x40#64) tl := fun b =>
    u64_wa _ (r48 b) (ctx_of8 (c0 := 0x48) (by omega))
      (cc_ap (c1 := 0x40) (c2 := 0x48) (by omega) (by omega) (by omega)) (u40 b)
  -- ldr x2, [x0, #0x40]
  refine sLd hT' hlt 0xaddc .W64 .X64 2 (.Offset (.gpr 0#5) 0x40#64) (mallocCtxAddr + 0x40#64)
    (fun _ => tl) rfl (fun b => by simp [(hT' b).regs, mallocCtxAddr])
    (fun b => (Q812C.u64_read (v40 b)).2) (fun b => by simp [Mem.writeSized, (Q812C.u64_read (v40 b)).1])
    (fun T hT => ?_)
  clear hT'
  -- sub x1, x1, #1
  refine stR_q837l hT hlt 0xade0 (.addSubImm .W64 .SUB (.gpr 1#5) (.gpr 1#5) 0x001#12 false)
    0x100bde4#64 1 (fun _ => W - 1#64) rfl
    (fun b => by rw [x_subi _ _ _ _ rfl rfl, (hT b).regs, (hT b).pc]; simp) (fun T hT' => ?_)
  clear hT
  have q28 : ∀ b, Q772.RwN ((m b).write64 (mallocCtxAddr + 0x48#64) (P + 4096#64))
      (mallocCtxAddr + 0x28#64) 8 := fun b => Q772.rwN_write64_q837l _ _ (r28 b)
  -- str x1, [x0, #0x28]
  refine sSt_q837l hT' hlt 0xade4 .X64 (.gpr 1#5) (.Offset (.gpr 0#5) 0x28#64) (mallocCtxAddr + 0x28#64)
    (fun _ => W - 1#64) rfl (fun b => by simp [(hT' b).regs, mallocCtxAddr]) q28
    (fun b => by simp [(hT' b).regs])
    (fun b => by simp only [Mem.writeSized]; exact Q772.code_write64_q837l _ (hT' b).code (q28 b))
    (fun T hT => ?_)
  clear hT'
  have hM2 : ∀ b, ((m b).write64 (mallocCtxAddr + 0x48#64) (P + 4096#64)).writeSized .X64
      (mallocCtxAddr + 0x28#64) (W - 1#64) = tM2 (m b) P W := fun b => rfl
  have hT2 := fun b => (hT b).cast_q837l rfl rfl (hM2 b) (fun _ => rfl)
  clear hT
  have hv : ∀ b (j : BitVec 5), j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 →
      upd (upd (upd (upd (upd (v b) 0#5 0x1011218#64) 2#5 (P + 4096#64)) 1#5 W) 2#5 tl) 1#5
        (W - 1#64) j = v b j := fun b j h0 h1 h2 => by simp [h0, h1, h2]
  by_cases ht : tl = 0#64
  · -- cbz x2 taken
    refine stJ_q837l hT2 hlt 0xade8 (.cbz .W64 false (.gpr 2#5) 0xffffffffffffff98#64) 0x100bd80#64 rfl
      (fun b => by simp [(hT2 b).regs, (hT2 b).pc, ht]) (fun T hT => ?_)
    clear hT2
    have q38 : ∀ b, Q772.RwN (tM2 (m b) P W) (mallocCtxAddr + 0x38#64) 8 := fun b =>
      Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (fun i hi => r38 b i (by omega)))
    -- str x21, [x0, #0x38]
    refine sSt_q837l hT hlt 0xad80 .X64 (.gpr 21#5) (.Offset (.gpr 0#5) 0x38#64) (mallocCtxAddr + 0x38#64)
      (fun _ => P) rfl (fun b => by simp [(hT b).regs, mallocCtxAddr]) q38
      (fun b => by simp [(hT b).regs, h21 b])
      (fun b => by simp only [Mem.writeSized]; exact Q772.code_write64_q837l _ (hT b).code (q38 b))
      (fun T hT' => ?_)
    clear hT
    refine stJ_q837l hT' hlt 0xad84 (.b 0x6c#64) 0x100bdf0#64 rfl
      (fun b => by simp [(hT' b).pc]) (fun T hT => ?_)
    exact H T _ hv (fun b => (hT b).cast_q837l rfl rfl (by simp only [tM3, if_pos ht]; rfl) (fun _ => rfl))
  · -- cbz x2 not taken
    refine stJ_q837l hT2 hlt 0xade8 (.cbz .W64 false (.gpr 2#5) 0xffffffffffffff98#64) 0x100bdec#64 rfl
      (fun b => by simp [(hT2 b).regs, (hT2 b).pc, ht]) (fun T hT => ?_)
    clear hT2
    have qT : ∀ b, Q772.RwN (tM2 (m b) P W) (tl + 8#64) 8 := fun b =>
      Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (rT ht b))
    -- str x21, [x2, #8]
    refine sSt_q837l hT hlt 0xadec .X64 (.gpr 21#5) (.Offset (.gpr 2#5) 8#64) (tl + 8#64)
      (fun _ => P) rfl (fun b => by simp [(hT b).regs]) qT
      (fun b => by simp [(hT b).regs, h21 b])
      (fun b => by simp only [Mem.writeSized]; exact Q772.code_write64_q837l _ (hT b).code (qT b))
      (fun T hT' => ?_)
    exact H T _ hv (fun b => (hT' b).cast_q837l rfl rfl (by simp only [tM3, if_neg ht]; rfl) (fun _ => rfl))

end

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_V
/-!
# q812 `__malloc_alloc_meta` (Brief R): the tail's writes

The tail writes `ctx+0x48`, `ctx+0x28`, `ctx+0x38` (no old tail) or the old tail's `next`,
`ctx+0x40`, the new page's first 20 bytes, and then (`tMf`) `ctx+0x18..0x28` and the first slot's
two words, or (`tMx`, the fictitious memory `carveBody` starts from) `ctx+0x18..0x28` only.
`SA0 ⊇ SA1 ⊇ … ⊇ SA4`: the bytes written from each stage on. `Wrote` facts for each stage.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2

theorem lazy_congr {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.isLazyFree a = m.isLazyFree a := by
  have e : ∀ m : Memory, m.isLazyFree a = match m.vmMeta a with
      | some v => v.lazyFree
      | none => false := fun m => by
    unfold Mem.isLazyFree Mem.vmMeta
    rcases m.cells a with _ | ⟨_ | ⟨p, v⟩, x⟩ <;> rfl
  rw [e, e, h]

theorem ctxR_in {c n : Nat} (hc : c + n ≤ 0x3a0) (hn : 0 < n) {y : BitVec 64}
    (h : InRange (mallocCtxAddr + BitVec.ofNat 64 c) n y) : InRange mallocCtxAddr 0x3a0 y := by
  unfold InRange at h ⊢; rw [ctxA c (by omega)] at h
  have e : (mallocCtxAddr : BitVec 64).toNat = 0x1011218 := rfl
  rw [e]; omega

theorem ctxR_img {c n : Nat} (hc : c + n ≤ 0x3a0) (hn : 0 < n) {y : BitVec 64}
    (h : InRange (mallocCtxAddr + BitVec.ofNat 64 c) n y) : InImage y :=
  ctx_image_q837l (ctxR_in hc hn h)

theorem ctxR_mut {c n : Nat} (hc : c + n ≤ 0x50) (hn : 0 < n) {y : BitVec 64}
    (h : InRange (mallocCtxAddr + BitVec.ofNat 64 c) n y) : CtxMut y := by
  left; unfold InRange at h ⊢; rw [ctxA c (by omega)] at h
  have e : (mallocCtxAddr : BitVec 64).toNat = 0x1011218 := rfl
  rw [e]; omega

theorem pR_sub {P : BitVec 64} {o n : Nat} (hP : P.toNat + 0x28 ≤ 2 ^ 64) (ho : o + n ≤ 0x28)
    {y : BitVec 64} (h : InRange (P + BitVec.ofNat 64 o) n y) : InRange P 0x28 y := by
  unfold InRange at h ⊢; rw [toNat_add_ofNat_q837l _ _ (by omega)] at h; omega

/-- Every written byte: a mutable context byte, the old tail's `next`, or the new page's head. -/
theorem sa0_cls {tl P : BitVec 64} {st : MallocngState} (hP : P.toNat + 0x28 ≤ 2 ^ 64)
    {y : BitVec 64} (h : SA0 tl st P y) : CtxMut y ∨ TailW st y ∨ InRange P 0x28 y := by
  rcases h with h | h | h | h | h | h | h | h
  · exact Or.inl (ctxR_mut (c := 0x48) (by omega) (by omega) h)
  · exact Or.inl (ctxR_mut (c := 0x28) (by omega) (by omega) h)
  · exact Or.inl (ctxR_mut (c := 0x38) (by omega) (by omega) h.2)
  · exact Or.inr (Or.inl h)
  · exact Or.inl (ctxR_mut (c := 0x40) (by omega) (by omega) h)
  · exact Or.inr (Or.inr (inRange_mono (a := 0) h (Nat.le_refl _) (by omega)))
  · exact Or.inl (ctxR_mut (c := 0x18) (by omega) (by omega) h)
  · exact Or.inr (Or.inr (pR_sub (o := 0x18) hP (by omega) h))

/-- A context word off the written bytes from stage 4 on. -/
theorem nSA4 {P : BitVec 64} (hPc : ∀ y, InRange P 0x28 y → ¬ InImage y)
    (hP : P.toNat + 0x28 ≤ 2 ^ 64) {c k : Nat} (hk : c + k ≤ 0x3a0)
    (h18 : c + k ≤ 0x18 ∨ 0x28 ≤ c) :
    ∀ i, i < k → ¬ SA4 P (mallocCtxAddr + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
  intro i hi h
  have hI := ctxB_img_q837l c i (by omega)
  rcases h with h | h | h
  · exact hPc _ (inRange_mono (a := 0) h (Nat.le_refl _) (by omega)) hI
  · unfold InRange at h; rw [ctxA 0x18 (by omega), ctxB_q837l c i (by omega)] at h; omega
  · exact hPc _ (pR_sub (o := 0x18) hP (by omega) h) hI

theorem nSA3 {P : BitVec 64} (hPc : ∀ y, InRange P 0x28 y → ¬ InImage y)
    (hP : P.toNat + 0x28 ≤ 2 ^ 64) {c k : Nat} (hk : c + k ≤ 0x3a0)
    (h18 : c + k ≤ 0x18 ∨ 0x28 ≤ c) (h40 : c + k ≤ 0x40 ∨ 0x48 ≤ c) :
    ∀ i, i < k → ¬ SA3 P (mallocCtxAddr + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
  intro i hi h
  rcases h with h | h
  · unfold InRange at h; rw [ctxA 0x40 (by omega), ctxB_q837l c i (by omega)] at h; omega
  · exact nSA4 hPc hP hk h18 i hi h

theorem nSA2 {tl P : BitVec 64} {st : MallocngState} (hPc : ∀ y, InRange P 0x28 y → ¬ InImage y)
    (htw : ∀ y, TailW st y → ¬ InImage y)
    (hP : P.toNat + 0x28 ≤ 2 ^ 64) {c k : Nat} (hk : c + k ≤ 0x3a0)
    (h18 : c + k ≤ 0x18 ∨ 0x28 ≤ c) (h40 : c + k ≤ 0x40 ∨ 0x48 ≤ c)
    (h38 : tl ≠ 0#64 ∨ c + k ≤ 0x38 ∨ 0x40 ≤ c) :
    ∀ i, i < k → ¬ SA2 tl st P (mallocCtxAddr + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
  intro i hi h
  rcases h with h | h | h
  · rcases h38 with h38 | h38
    · exact h38 h.1
    · have h2 := h.2
      unfold InRange at h2; rw [ctxA 0x38 (by omega), ctxB_q837l c i (by omega)] at h2; omega
  · exact htw _ h (ctxB_img_q837l c i (by omega))
  · exact nSA3 hPc hP hk h18 h40 i hi h

theorem nSA1 {tl P : BitVec 64} {st : MallocngState} (hPc : ∀ y, InRange P 0x28 y → ¬ InImage y)
    (htw : ∀ y, TailW st y → ¬ InImage y)
    (hP : P.toNat + 0x28 ≤ 2 ^ 64) {c k : Nat} (hk : c + k ≤ 0x3a0)
    (h18 : c + k ≤ 0x18 ∨ 0x28 ≤ c) (h40 : c + k ≤ 0x40 ∨ 0x48 ≤ c)
    (h38 : tl ≠ 0#64 ∨ c + k ≤ 0x38 ∨ 0x40 ≤ c) (h28 : c + k ≤ 0x28 ∨ 0x30 ≤ c) :
    ∀ i, i < k → ¬ SA1 tl st P (mallocCtxAddr + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
  intro i hi h
  rcases h with h | h
  · unfold InRange at h; rw [ctxA 0x28 (by omega), ctxB_q837l c i (by omega)] at h; omega
  · exact nSA2 hPc htw hP hk h18 h40 h38 i hi h

theorem nSA0 {tl P : BitVec 64} {st : MallocngState} (hPc : ∀ y, InRange P 0x28 y → ¬ InImage y)
    (htw : ∀ y, TailW st y → ¬ InImage y)
    (hP : P.toNat + 0x28 ≤ 2 ^ 64) {c k : Nat} (hk : c + k ≤ 0x3a0)
    (h18 : c + k ≤ 0x18 ∨ 0x28 ≤ c) (h40 : c + k ≤ 0x40 ∨ 0x48 ≤ c)
    (h38 : tl ≠ 0#64 ∨ c + k ≤ 0x38 ∨ 0x40 ≤ c) (h28 : c + k ≤ 0x28 ∨ 0x30 ≤ c)
    (h48 : c + k ≤ 0x48 ∨ 0x50 ≤ c) :
    ∀ i, i < k → ¬ SA0 tl st P (mallocCtxAddr + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
  intro i hi h
  rcases h with h | h
  · unfold InRange at h; rw [ctxA 0x48 (by omega), ctxB_q837l c i (by omega)] at h; omega
  · exact nSA1 hPc htw hP hk h18 h40 h38 h28 i hi h

/-- The writes from stage 6 (`tM6`) on: to `tMf` and to `tMx`. -/
theorem wF {m : Memory} {P : BitVec 64} (hP : P.toNat + 0x28 ≤ 2 ^ 64)
    (r18 : Q772.RwN m (mallocCtxAddr + 0x18#64) 16) (rP : Q772.RwN m (P + 0x18#64) 16) :
    Q772.Wrote (SF P) m (tMf m P) := by
  have e18 : (mallocCtxAddr + 0x18#64).toNat + 16 ≤ 2 ^ 64 := by
    have := ctxA 0x18 (by omega); rw [this]; omega
  have eP : (P + 0x18#64).toNat + 16 ≤ 2 ^ 64 := by rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega
  have r20 : Q772.RwN m (mallocCtxAddr + 0x20#64) 8 := fun i hi => by
    have := r18 (8 + i) (by omega)
    rwa [← add_ofNat_add_q837l] at this
  have rP8 : Q772.RwN m (P + 0x18#64 + 8#64) 8 := fun i hi => by
    have := rP (8 + i) (by omega)
    rwa [← add_ofNat_add_q837l] at this
  have w1 := Q772.Wrote.w64_q837l (A := SF P) (m := m) (P + 0x18#64 + 40#64)
    (a := mallocCtxAddr + 0x18#64) (fun i hi => Or.inl (inRange_add_q837l e18 (by omega)))
    (fun i hi => r18 i (by omega))
  have w2 := w1.trans_q837l (Q772.Wrote.w64_q837l (a := mallocCtxAddr + 0x20#64) 100#64
    (fun i hi => Or.inl (ctx20_in hi)) (w1.rwN r20))
  have w3 := w2.trans_q837l (Q772.Wrote.w64_q837l (a := P + 0x18#64) 0#64
    (fun i hi => Or.inr (inRange_add_q837l eP (by omega))) (w2.rwN (fun i hi => rP i (by omega))))
  exact w3.trans_q837l (Q772.Wrote.w64_q837l (a := P + 0x18#64 + 8#64) 0#64
    (fun i hi => Or.inr (in16 eP hi)) (w3.rwN rP8))

theorem wX {m : Memory} {P : BitVec 64} (r18 : Q772.RwN m (mallocCtxAddr + 0x18#64) 16) :
    Q772.Wrote (SF P) m (tMx m P) := by
  have e18 : (mallocCtxAddr + 0x18#64).toNat + 16 ≤ 2 ^ 64 := by
    have := ctxA 0x18 (by omega); rw [this]; omega
  have r20 : Q772.RwN m (mallocCtxAddr + 0x20#64) 8 := fun i hi => by
    have := r18 (8 + i) (by omega)
    rwa [← add_ofNat_add_q837l] at this
  have w1 := Q772.Wrote.w64_q837l (A := SF P) (m := m) (P + 0x18#64)
    (a := mallocCtxAddr + 0x18#64) (fun i hi => Or.inl (inRange_add_q837l e18 (by omega)))
    (fun i hi => r18 i (by omega))
  exact w1.trans_q837l (Q772.Wrote.w64_q837l (a := mallocCtxAddr + 0x20#64) (BitVec.ofNat 64 101)
    (fun i hi => Or.inl (ctx20_in hi)) (w1.rwN r20))

/-- Stage 3 (`tM3`) to stage 6 (`tM6`). -/
theorem w36 {m : Memory} {P σ : BitVec 64} (hP : P.toNat + 0x28 ≤ 2 ^ 64)
    (r40 : Q772.RwN m (mallocCtxAddr + 0x40#64) 8) (rP : Q772.RwN m P 0x14) :
    Q772.Wrote (SA3 P) m (tM6 m P σ) ∧
      Q772.Wrote (SA4 P) (m.write64 (mallocCtxAddr + 0x40#64) P) (tM6 m P σ) ∧
      Q772.Wrote (S5 P) ((m.write64 (mallocCtxAddr + 0x40#64) P).write64 P σ) (tM6 m P σ) := by
  have e40 := ctx_of8 (c0 := 0x40) (by omega)
  have r16 : Q772.RwN m (P + 0x10#64) 4 := rwN_sub rP 0x10 4 (by omega)
  have w3 := Q772.Wrote.w32 (A := S5 P) (m := (m.write64 (mallocCtxAddr + 0x40#64) P).write64 P σ)
    101#32 (a := P + 0x10#64) (fun i hi => Or.inl (inRange_add_q837l (by
      rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega) hi))
    (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ r16))
  have w2 := Q772.Wrote.w64_q837l (A := SA4 P) (m := m.write64 (mallocCtxAddr + 0x40#64) P) σ (a := P)
    (fun i hi => Or.inl (inRange_add_q837l (by omega) (show i < 0x14 by omega)))
    (Q772.rwN_write64_q837l _ _ (fun i hi => rP i (by omega)))
  have s54 : ∀ y, S5 P y → SA4 P y := fun y h => by
    rcases h with h | h
    · exact Or.inl (by unfold InRange at h ⊢; rw [toNat_add_ofNat_q837l _ _ (by omega)] at h; omega)
    · exact Or.inr h
  have W4 := w2.trans_q837l (w3.mono_q837l s54)
  have w1 := Q772.Wrote.w64_q837l (A := SA3 P) (m := m) P (a := mallocCtxAddr + 0x40#64)
    (fun i hi => Or.inl (inRange_add_q837l e40 hi)) r40
  exact ⟨w1.trans_q837l (W4.mono_q837l (fun y h => Or.inr h)), W4, w3⟩

/-- Stage 0 (the memory at `0x100bdcc`) to stage 3 (`tM3`). -/
theorem w03 {m : Memory} {P W tl : BitVec 64} {st : MallocngState} (htl : st.metaAreaTail = tl)
    (r28 : Q772.RwN m (mallocCtxAddr + 0x28#64) 8) (r38 : Q772.RwN m (mallocCtxAddr + 0x38#64) 0x18)
    (rT : tl ≠ 0#64 → Q772.RwN m (tl + 8#64) 8)
    (hT : tl ≠ 0#64 → (tl + 8#64).toNat + 8 ≤ 2 ^ 64) :
    (∀ Z : Memory, ∀ A : BitVec 64 → Prop, Q772.Wrote A (tM3 tl m P W) Z →
      (∀ y, A y → SA3 P y) → Q772.Wrote (SA0 tl st P) m Z ∧
        Q772.Wrote (SA1 tl st P) (m.write64 (mallocCtxAddr + 0x48#64) (P + 4096#64)) Z ∧
        Q772.Wrote (SA2 tl st P) (tM2 m P W) Z) := by
  intro Z A hZ hA
  have r48 : Q772.RwN m (mallocCtxAddr + 0x48#64) 8 := fun i hi => by
    have := r38 (0x10 + i) (by omega)
    rwa [← add_ofNat_add_q837l] at this
  have e48 := ctx_of8 (c0 := 0x48) (by omega)
  have e28 := ctx_of8 (c0 := 0x28) (by omega)
  have e38 := ctx_of8 (c0 := 0x38) (by omega)
  have W3 : Q772.Wrote (SA2 tl st P) (tM2 m P W) Z := by
    have h23 : Q772.Wrote (SA2 tl st P) (tM2 m P W) (tM3 tl m P W) := by
      unfold tM3
      by_cases ht : tl = 0#64
      · rw [if_pos ht]
        exact Q772.Wrote.w64_q837l P (fun i hi => Or.inl ⟨ht, inRange_add_q837l e38 hi⟩)
          (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (fun i hi => r38 i (by omega))))
      · rw [if_neg ht]
        exact Q772.Wrote.w64_q837l P (fun i hi => Or.inr (Or.inl ⟨by rw [htl]; exact ht,
            by rw [htl]; exact inRange_add_q837l (hT ht) hi⟩))
          (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (rT ht)))
    exact h23.trans_q837l (hZ.mono_q837l (fun y h => Or.inr (Or.inr (hA y h))))
  have W2 : Q772.Wrote (SA1 tl st P) (m.write64 (mallocCtxAddr + 0x48#64) (P + 4096#64)) Z :=
    (Q772.Wrote.w64_q837l (W - 1#64) (a := mallocCtxAddr + 0x28#64)
      (fun i hi => Or.inl (inRange_add_q837l e28 hi)) (Q772.rwN_write64_q837l _ _ r28)).trans_q837l
      (W3.mono_q837l (fun y h => Or.inr h))
  refine ⟨?_, W2, W3⟩
  exact (Q772.Wrote.w64_q837l (P + 4096#64) (a := mallocCtxAddr + 0x48#64)
    (fun i hi => Or.inl (inRange_add_q837l e48 hi)) r48).trans_q837l (W2.mono_q837l (fun y h => Or.inr h))

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_W
/-!
# q812 `__malloc_alloc_meta` (Brief R): `QA` from the slow path's tail

`TailH`: what a path of the slow path (new page `a.P`) leaves at `0x100bdcc` (memory `Mt`, OS
state `O`): the frame, the context's words, the new page read-write and in the new mappings `NR`,
the bytes and permissions kept off `NR` (bytes also off the stack window and the context's mutable
words), and the region facts of `npSt p.st a`. `slowTail`: then the run from `0x100bdcc` ends in
`QA` (tails `tailA`, `tailB`; final state `slowFin` with `npBody` and `carveBody`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2

theorem thr32 {A : BitVec 64 → Prop} {m m' : Memory} {x : BitVec 64} {v : BitVec 32}
    (W : Q772.Wrote A m m') (h : ∀ i, i < 4 → ¬ A (x + BitVec.ofNat 64 i)) (hb : U32At m x v) :
    U32At m' x v :=
  bytesAt_wrote W (fun i hi => h i (by rw [len_leBytes32_q837l] at hi; exact hi)) hb

theorem rwN_tM3 {tl P W x : BitVec 64} {m : Memory} {n : Nat} (h : Q772.RwN m x n) :
    Q772.RwN (tM3 tl m P W) x n := by
  unfold tM3 tM2
  split <;> exact Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ h))

theorem pP_nat {P : BitVec 64} (hP : P.toNat + 0x28 ≤ 2 ^ 64) {o i : Nat} (h : o + i < 0x28) :
    (P + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = P.toNat + o + i := by
  rw [add_ofNat_add_q837l, toNat_add_ofNat_q837l _ _ (by omega)]; omega

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem slowTail_q837l_oai {k : State → State} (c : AC env p s) (hring : p.st.freeMetaRing = [])
    (hc0 : p.st.availMetaCount = 0) (hinit : p.st.initDone = 1) {a : NPArgs}
    {rs' : List (BitVec 64 × Nat)} {NR : BitVec 64 → Prop} {Mt : Bool → Memory}
    {O : Bool → LinuxOsState} (H : TailH env p s a rs' NR Mt O) {S : Bool → State}
    {v : Bool → BitVec 5 → BitVec 64}
    (hS : ∀ b, SV (s b) (S b) 0x100bdcc#64 (fB (s false).sp) (Mt b) (v b) none (O b))
    (h20 : ∀ b, v b 20#5 = 0x1011000#64) (h21 : ∀ b, v b 21#5 = a.P)
    (hhi : ∀ b (j : BitVec 5), 25 ≤ j.toNat → j ≠ 29#5 → j ≠ 30#5 → v b j = (s b).regs.read j) :
    TR k s S (QA env p s) := by
  have hsi := c.si_q837l
  have hsep0 := (c.mb_q837l false).2.1
  have hPo : a.P.toNat + 0x28 ≤ 2 ^ 64 := by have := H.pHi; omega
  have nrI : ∀ x, NR x → ¬ env.others x ∧ ¬ InImage x := fun x h =>
    ⟨(H.sep.1 x (H.nreg x h)).2.2.1, (H.sep.1 x (H.nreg x h)).2.2.2⟩
  have nrW : ∀ b x, NR x → (s b).mem.perm x ≠ some Perm.rw := fun b x h e => by
    rcases H.nfz b x h with e' | e' <;> rw [e'] at e <;> cases e
  have twM : ∀ x, TailW p.st x → InMetaArea p.st x := fun x h => by
    obtain ⟨z, hz, -, hr⟩ := tailW_meta hsi h
    exact ⟨z, hz, hr⟩
  have twI : ∀ x, TailW p.st x → ¬ env.others x ∧ ¬ InImage x := fun x h =>
    ⟨(hsep0.1 x (Or.inr (Or.inl (twM x h)))).2.2.1, (hsep0.1 x (Or.inr (Or.inl (twM x h)))).2.2.2⟩
  have twR : ∀ b x, TailW p.st x → IsRw (s b).mem x := fun b x h =>
    meta_rw (c.mb_q837l b).1.2.1 (twM x h)
  have twN : ∀ x, TailW p.st x → ¬ NR x := fun x h hn => nrW false x hn (twR false x h).1
  have pN : ∀ y, InRange a.P 0x28 y → NR y := fun y h => by
    obtain ⟨e, hl⟩ := inRange_off h; rw [e]; exact H.pnr _ (by omega)
  have hPc : ∀ y, InRange a.P 0x28 y → ¬ InImage y := fun y h => (nrI y (pN y h)).2
  have htw : ∀ y, TailW p.st y → ¬ InImage y := fun y h => (twI y h).2
  have isRwT : ∀ b y, ¬ NR y → IsRw (s b).mem y → IsRw (Mt b) y := fun b y hn h =>
    Q772.isRw_congr_q837l (H.pv b y hn) h
  have ctxRwT : ∀ b (c0 n : Nat), c0 + n ≤ 0x3a0 →
      Q772.RwN (Mt b) (mallocCtxAddr + BitVec.ofNat 64 c0) n := fun b c0 n h i hi => by
    have hw := ctx_word_q837l c0 i (by omega)
    exact isRwT b _ (fun hn => (nrI _ hn).2 (ctx_image_q837l hw)) (ctx_rw_q837l (c.mb_q837l b).1.1 (Or.inl hw))
  have tB : p.st.metaAreaTail ≠ 0#64 → p.st.metaAreaTail.toNat + 4096 ≤ 2 ^ 48 := fun ht => by
    obtain ⟨z, hz, hzb, -⟩ := tailW_meta hsi (x := p.st.metaAreaTail + 8#64)
      ⟨ht, by unfold InRange; omega⟩
    have := ma_nat hsi hz; rw [← hzb]; omega
  have tB8 : p.st.metaAreaTail ≠ 0#64 →
      (p.st.metaAreaTail + 8#64).toNat = p.st.metaAreaTail.toNat + 8 :=
    fun ht => toNat_add_ofNat_q837l _ _ (by have := tB ht; omega)
  have rT : p.st.metaAreaTail ≠ 0#64 → ∀ b, Q772.RwN (Mt b) (p.st.metaAreaTail + 8#64) 8 :=
    fun ht b i hi => by
      have hw : TailW p.st (p.st.metaAreaTail + 8#64 + BitVec.ofNat 64 i) :=
        ⟨ht, inRange_add_q837l (by rw [tB8 ht]; have := tB ht; omega) hi⟩
      exact isRwT b _ (twN _ hw) (twR b _ hw)
  -- the written bytes are off `others`
  have saO : ∀ y, SA0 p.st.metaAreaTail p.st a.P y → ¬ env.others y := fun y h => by
    rcases sa0_cls hPo h with h | h | h
    · exact fun ho => env.others_offImage y ho (ctx_byte_fp h).2
    · exact (twI y h).1
    · exact (nrI y (pN y h)).1
  have frO : ∀ (o : Nat), o + 8 ≤ 0x50 → ∀ i, i < 8 →
      ¬ SA0 p.st.metaAreaTail p.st a.P (fB (s false).sp + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o ho i hi h => saO _ h (c.winOth false (win50_set_q837l c.sp80_q837l o ho i hi))
  -- the memories
  let W := BitVec.ofNat 64 (a.cnt + 1)
  let tl := p.st.metaAreaTail
  let M3 := fun b => tM3 tl (Mt b) a.P W
  let M6 := fun b => tM6 (M3 b) a.P p.st.secret
  let Mf := fun b => tMf (M6 b) a.P
  let Mx := fun b => tMx (M6 b) a.P
  have r40_3 : ∀ b, Q772.RwN (M3 b) (mallocCtxAddr + 0x40#64) 8 := fun b =>
    rwN_tM3 (ctxRwT b 0x40 8 (by omega))
  have rP3 : ∀ b, Q772.RwN (M3 b) a.P 0x28 := fun b =>
    rwN_tM3 (fun i hi => H.prw b i (by omega))
  have W36 := fun b => w36 (σ := p.st.secret) hPo (r40_3 b) (fun i hi => rP3 b i (by omega))
  have r18_6 : ∀ b, Q772.RwN (M6 b) (mallocCtxAddr + 0x18#64) 16 := fun b =>
    (W36 b).1.rwN (rwN_tM3 (ctxRwT b 0x18 16 (by omega)))
  have rP18_6 : ∀ b, Q772.RwN (M6 b) (a.P + 0x18#64) 16 := fun b =>
    (W36 b).1.rwN (rwN_sub (rP3 b) 0x18 16 (by omega))
  have WF : ∀ b, Q772.Wrote (SF a.P) (M6 b) (Mf b) := fun b => wF hPo (r18_6 b) (rP18_6 b)
  have WX : ∀ b, Q772.Wrote (SF a.P) (M6 b) (Mx b) := fun b => wX (r18_6 b)
  have tBnd : tl ≠ 0#64 → (tl + 8#64).toNat + 8 ≤ 2 ^ 64 := fun ht => by
    rw [tB8 ht]; have := tB ht; omega
  have sfA : ∀ y, SF a.P y → SA3 a.P y := fun y h => Or.inr (Or.inr h)
  have W0f := fun b => w03 (P := a.P) (W := W) (tl := tl) (st := p.st) rfl
    (ctxRwT b 0x28 8 (by omega)) (ctxRwT b 0x38 0x18 (by omega)) (fun ht => rT ht b) tBnd
    (Mf b) (SA3 a.P) ((W36 b).1.trans_q837l ((WF b).mono_q837l sfA)) (fun y h => h)
  have W0x := fun b => w03 (P := a.P) (W := W) (tl := tl) (st := p.st) rfl
    (ctxRwT b 0x28 8 (by omega)) (ctxRwT b 0x38 0x18 (by omega)) (fun ht => rT ht b) tBnd
    (Mx b) (SA3 a.P) ((W36 b).1.trans_q837l ((WX b).mono_q837l sfA)) (fun y h => h)
  have W06 := fun b => w03 (P := a.P) (W := W) (tl := tl) (st := p.st) rfl
    (ctxRwT b 0x28 8 (by omega)) (ctxRwT b 0x38 0x18 (by omega)) (fun ht => rT ht b) tBnd
    (M6 b) (SA3 a.P) (W36 b).1 (fun y h => h)
  -- frame reads
  have frd : ∀ (Z : Bool → Memory), (∀ b, Q772.Wrote (SA0 tl p.st a.P) (Mt b) (Z b)) →
      ∀ b (o : Nat), o + 8 ≤ 0x50 → (Z b).read64 (fB (s false).sp + BitVec.ofNat 64 o) =
        (Mt b).read64 (fB (s false).sp + BitVec.ofNat 64 o) := fun Z hZ b o ho =>
    Q772.read64_congr_q837l (P := fun x => ¬ SA0 tl p.st a.P x) (fun x hx => (hZ b).rd x hx) _
      (frO o ho)
  have frf := frd Mf (fun b => (W0f b).1)
  have fr6 := frd M6 (fun b => (W06 b).1)
  have e8 : fB (s false).sp + 8#64 = fB (s false).sp + BitVec.ofNat 64 8 := rfl
  have e0 : fB (s false).sp = fB (s false).sp + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  have e18 : fB (s false).sp + 0x10#64 + 8#64 = fB (s false).sp + BitVec.ofNat 64 0x18 :=
    add_ofNat_add_q837l _ _ _
  have e28 : fB (s false).sp + 0x20#64 + 8#64 = fB (s false).sp + BitVec.ofNat 64 0x28 :=
    add_ofNat_add_q837l _ _ _
  have e38 : fB (s false).sp + 0x30#64 + 8#64 = fB (s false).sp + BitVec.ofNat 64 0x38 :=
    add_ofNat_add_q837l _ _ _
  -- the tail
  refine tailA hS c.hlt_q837l (W := W) (tl := tl) h20 h21 H.u28 H.u40
    (fun b => ctxRwT b 0x38 0x18 (by omega)) rT (fun T v' hv' hT => ?_)
  have hσ : ∀ b, U64At (M3 b) mallocCtxAddr p.st.secret := fun b => by
    have W03 := (w03 (P := a.P) (W := W) (tl := tl) (st := p.st) rfl
      (ctxRwT b 0x28 8 (by omega)) (ctxRwT b 0x38 0x18 (by omega)) (fun ht => rT ht b) tBnd
      (M3 b) (fun _ => False) (Q772.Wrote.refl _ _) (fun y h => h.elim)).1
    refine thr64_q837l W03 (fun i hi h => ?_) (H.u0 b)
    have := nSA0 (tl := tl) (st := p.st) hPc htw hPo (c := 0) (k := 8) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) i hi
    rw [show mallocCtxAddr + BitVec.ofNat 64 0 = mallocCtxAddr from BitVec.add_zero _] at this
    exact this h
  refine tailB (m := M3) (P := a.P) (σ := p.st.secret) (Y := (s false).regs.read 30) hT (fB_ret _) c.hlt_q837l
    (fun b => c.sp b) c.hal_q837l (fun b => c.ra_ne b _ (by decide) (by decide))
    (fun b => by rw [hv' b 20#5 (by decide) (by decide) (by decide)]; exact h20 b)
    (fun b => by rw [hv' b 21#5 (by decide) (by decide) (by decide)]; exact h21 b) hσ
    (fun b => rwN_tM3 (ctxRwT b 0x18 16 (by omega))) r40_3 rP3 hPo hPc
    (fun b o ho => rwN_tM3 (H.fw b o ho))
    (fun b => by
      show (Mf b).read64 _ = _
      rw [e8, frf b 8 (by omega), ← e8, H.fr30 b, c.x30 b])
    (fun T r q0 q19 q20 q21 q22 q23 q24 q29 q30 qhi hT2 => ?_)
  clear hT
  have hT' : ∀ b, SV (s b) (T b) ((s b).regs.read 30) (s b).sp (Mf b) (r b) none (O b) :=
    fun b => (hT2 b).cast_q837l (c.x30 b).symm (c.sp b).symm rfl (fun _ => rfl)
  clear hT2
  refine doneA hT' ?_
  have eI := ist_self hinit
  have hPo4 : a.P.toNat + 4096 ≤ 2 ^ 64 := by have := H.pHi; omega
  -- exclusions
  have twSA3 : ∀ y, TailW p.st y → ¬ SA3 a.P y := fun y hw h => by
    rcases h with h | h | h | h
    · exact htw y hw (ctxR_img (c := 0x40) (n := 8) (by omega) (by omega) h)
    · exact twN y hw (pN y (inRange_mono (a := 0) h (Nat.le_refl _) (by omega)))
    · exact htw y hw (ctxR_img (c := 0x18) (n := 16) (by omega) (by omega) h)
    · exact twN y hw (pN y (pR_sub (o := 0x18) hPo (by omega) h))
  have pS5 : ∀ i, i < 8 → ¬ S5 a.P (a.P + BitVec.ofNat 64 i) := fun i hi h => by
    have hPi : (a.P + BitVec.ofNat 64 i).toNat = a.P.toNat + i := toNat_add_ofNat_q837l _ _ (by omega)
    rcases h with h | h | h
    · unfold InRange at h; rw [hPi, toNat_add_ofNat_q837l _ _ (by omega)] at h; omega
    · exact hPc _ (inRange_add_q837l hPo (by omega)) (ctxR_img (c := 0x18) (n := 16) (by omega) (by omega) h)
    · unfold InRange at h; rw [hPi, toNat_add_ofNat_q837l _ _ (by omega)] at h; omega
  have p16SF : ∀ i, i < 4 → ¬ SF a.P (a.P + 0x10#64 + BitVec.ofNat 64 i) := fun i hi h => by
    have hPi := pP_nat hPo (o := 0x10) (i := i) (by omega)
    rcases h with h | h
    · exact hPc _ (by rw [add_ofNat_add_q837l]; exact inRange_add_q837l hPo (by omega))
        (ctxR_img (c := 0x18) (n := 16) (by omega) (by omega) h)
    · unfold InRange at h; rw [hPi, toNat_add_ofNat_q837l _ _ (by omega)] at h; omega
  have hP18 : ∀ y, InRange (a.P + 0x18#64) 8 y → ¬ InImage y := fun y h =>
    hPc y (pR_sub (o := 0x18) hPo (by omega) h)
  have hP20 : ∀ y, InRange (a.P + 0x18#64 + 8#64) 8 y → ¬ InImage y := fun y h => by
    rw [add_ofNat_add_q837l] at h; exact hPc y (pR_sub (o := 0x20) hPo (by omega) h)
  have eP18 : (a.P + 0x18#64).toNat = a.P.toNat + 0x18 := toNat_add_ofNat_q837l _ _ (by omega)
  have eP20 : (a.P + 0x18#64 + 8#64).toNat = a.P.toNat + 0x20 := by
    rw [add_ofNat_add_q837l, toNat_add_ofNat_q837l _ _ (by omega)]
  have r20_6 : ∀ b, Q772.RwN (M6 b) (mallocCtxAddr + 0x20#64) 8 := fun b => by
    have := rwN_sub (r18_6 b) 8 8 (by omega)
    rwa [add_ofNat_add_q837l] at this
  -- the zeroed words and the carve's context words in `Mf`
  have rA : ∀ b, Q772.RwN (((M6 b).write64 (mallocCtxAddr + 0x18#64) (a.P + 0x18#64 + 40#64)).write64
      (mallocCtxAddr + 0x20#64) 100#64) (a.P + 0x18#64) 8 := fun b =>
    Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (fun i hi => rP18_6 b i (by omega)))
  have rA8 : ∀ b, Q772.RwN ((((M6 b).write64 (mallocCtxAddr + 0x18#64) (a.P + 0x18#64 + 40#64)).write64
      (mallocCtxAddr + 0x20#64) 100#64).write64 (a.P + 0x18#64) 0#64) (a.P + 0x18#64 + 8#64) 8 :=
    fun b => by
      refine Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ ?_))
      exact rwN_sub (rP18_6 b) 8 8 (by omega)
  have zA : ∀ b, U64At (Mf b) (a.P + 0x18#64) 0#64 := fun b =>
    u64_wa _ (rA8 b) (by rw [eP20]; omega)
      (fun i hi h => by
        unfold InRange at h; rw [eP20, toNat_add_ofNat_q837l _ _ (by omega), eP18] at h; omega)
      (u64_w64_q837l (rA b))
  have zA8 : ∀ b, U64At (Mf b) (a.P + 0x18#64 + 8#64) 0#64 := fun b => u64_w64_q837l (rA8 b)
  have cf20 : ∀ b, U64At (Mf b) (mallocCtxAddr + 0x20#64) 100#64 := fun b =>
    u64_wa _ (rA8 b) (by rw [eP20]; omega) (off_ctx hP20 (c := 0x20) (k := 8) (by omega))
      (u64_wa _ (rA b) (by rw [eP18]; omega) (off_ctx hP18 (c := 0x20) (k := 8) (by omega))
        (u64_w64_q837l (Q772.rwN_write64_q837l _ _ (r20_6 b))))
  have cf18 : ∀ b, U64At (Mf b) (mallocCtxAddr + 0x18#64) (a.P + 0x18#64 + 40#64) := fun b =>
    u64_wa _ (rA8 b) (by rw [eP20]; omega) (off_ctx hP20 (c := 0x18) (k := 8) (by omega))
      (u64_wa _ (rA b) (by rw [eP18]; omega) (off_ctx hP18 (c := 0x18) (k := 8) (by omega))
        (u64_wa _ (Q772.rwN_write64_q837l _ _ (r20_6 b)) (ctx_of8 (c0 := 0x20) (by omega))
          (cc_ap (c1 := 0x18) (c2 := 0x20) (by omega) (by omega) (by omega))
          (u64_w64_q837l (fun i hi => r18_6 b i (by omega)))))
  -- the fictitious memory's words
  have WM3x : ∀ b, Q772.Wrote (SA3 a.P) (M3 b) (Mx b) := fun b => (W36 b).1.trans_q837l ((WX b).mono_q837l sfA)
  have hNP : ∀ b, NPH env p.L p.st rs' a (s b) { T b with mem := Mx b } NR := fun b => by
    refine
      { pv := fun x hx => ⟨((W0x b).1.perm x).trans (H.pv b x hx).1,
          ((W0x b).1.vm x).trans (H.pv b x hx).2⟩
        rd := fun x h1 h2 h3 h4 => ?_
        nrw := fun x hx => nrW b x hx
        nreg := H.nreg
        pfr := fun i hi => nrW b _ (H.pnr i hi)
        pAl := H.pAl
        pLo := H.pLo
        pHi := H.pHi
        prw := fun i hi => (W0x b).1.isRw_q837l (H.prw b i hi)
        psec := ?_
        p101 := ?_
        tnext := fun ht => ?_
        f0 := ?_
        f8 := thr32 (W0x b).1 (nSA0 hPc htw hPo (c := 8) (k := 4) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)) (H.u8 b)
        fc := thr32 (W0x b).1 (nSA0 hPc htw hPo (c := 0xc) (k := 4) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)) (H.uc b)
        f10 := thr64_q837l (W0x b).1 (nSA0 hPc htw hPo (c := 0x10) (k := 8) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)) (H.u10 b)
        f18 := u64_wa _ (Q772.rwN_write64_q837l _ _ (r20_6 b)) (ctx_of8 (c0 := 0x20) (by omega))
          (cc_ap (c1 := 0x18) (c2 := 0x20) (by omega) (by omega) (by omega))
          (u64_w64_q837l (fun i hi => r18_6 b i (by omega)))
        f20 := u64_w64_q837l (Q772.rwN_write64_q837l _ _ (r20_6 b))
        f28 := ?_
        f30 := thr64_q837l (W0x b).1 (nSA0 hPc htw hPo (c := 0x30) (k := 8) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)) (H.u30 b)
        f38 := ?_
        f40 := thr64_q837l ((W36 b).2.1.trans_q837l ((WX b).mono_q837l (fun y h => Or.inr h)))
          (nSA4 hPc hPo (c := 0x40) (k := 8) (by omega) (by omega)) (u64_w64_q837l (r40_3 b))
        f48 := ?_
        f398 := thr64_q837l (W0x b).1 (nSA0 hPc htw hPo (c := 0x398) (k := 8) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)) (H.u398 b)
        brk := by show (T b).os.brk = _; rw [(hT' b).os]; exact H.brk b
        brkS := by show (T b).os.brkStart = _; rw [(hT' b).os]; exact (H.osf b).1
        sep := H.sep
        air := H.air
        rmap := fun x hx => by
          show ((Mx b).perm x).isSome = true
          rw [(W0x b).1.perm x]; exact H.rmap b x hx
        pnone := fun i hi => by
          show (Mx b).perm _ = _
          rw [(W0x b).1.perm _]; exact H.pnone b i hi
        si1 := H.si1
        si2 := H.si2
        si3 := H.si3
        si4 := H.si4
        si5 := H.si5
        si6 := H.si6 }
    · show (Mx b).read8 x = _
      rw [(W0x b).1.rd x (fun hs => by
        rcases sa0_cls hPo hs with h | h | h
        · exact h2 h
        · exact h3 h
        · exact h1 (pN x h))]
      exact H.rd b x (by
        rintro (h | h | h)
        · exact h4 ((c.sec b).2.2 x (c.win336_q837l b h))
        · exact h2 h
        · exact h1 h)
    · refine thr64_q837l ((W36 b).2.2.trans_q837l ((WX b).mono_q837l (fun y h => Or.inr h))) pS5 ?_
      exact u64_w64_q837l (Q772.rwN_write64_q837l _ _ (fun i hi => rP3 b i (by omega)))
    · refine thr32 (WX b) p16SF ?_
      exact u32_w32 101#32 (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (rwN_sub (rP3 b) 0x10 4
        (by omega))))
    · have e3 : M3 b = (tM2 (Mt b) a.P W).write64 (p.st.metaAreaTail + 8#64) a.P := by
        show tM3 tl (Mt b) a.P W = _
        unfold tM3; rw [if_neg ht]
      refine thr64_q837l (WM3x b) (fun i hi => twSA3 _ ⟨ht, inRange_add_q837l (tBnd ht) hi⟩) ?_
      rw [e3]
      exact u64_w64_q837l (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (rT ht b)))
    · refine thr64_q837l (W0x b).1 (fun i hi h => ?_) (H.u0 b)
      have := nSA0 (tl := tl) (st := p.st) hPc htw hPo (c := 0) (k := 8) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) i hi
      rw [show mallocCtxAddr + BitVec.ofNat 64 0 = mallocCtxAddr from BitVec.add_zero _] at this
      exact this h
    · have ew : W - 1#64 = BitVec.ofNat 64 a.cnt := by
        show BitVec.ofNat 64 (a.cnt + 1) - 1#64 = _
        rw [ofNat_sub1 _ (by omega) H.cnt, Nat.add_sub_cancel]
      have := thr64_q837l (W0x b).2.2 (nSA2 hPc htw hPo (c := 0x28) (k := 8) (by omega) (by omega)
        (by omega) (by omega)) (u64_w64_q837l (Q772.rwN_write64_q837l _ _ (ctxRwT b 0x28 8 (by omega))))
      rw [ew] at this; exact this
    · show U64At (Mx b) _ (if p.st.metaAreaTail = 0#64 then a.P else p.st.metaAreaHead)
      by_cases ht : p.st.metaAreaTail = 0#64
      · rw [if_pos ht]
        have e3 : M3 b = (tM2 (Mt b) a.P W).write64 (mallocCtxAddr + 0x38#64) a.P := by
          show tM3 tl (Mt b) a.P W = _
          unfold tM3; rw [if_pos ht]
        refine thr64_q837l (WM3x b) (nSA3 hPc hPo (c := 0x38) (k := 8) (by omega) (by omega) (by omega)) ?_
        rw [e3]
        exact u64_w64_q837l (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (ctxRwT b 0x38 8 (by omega))))
      · rw [if_neg ht]
        exact thr64_q837l (W0x b).1 (nSA0 hPc htw hPo (c := 0x38) (k := 8) (by omega) (by omega)
          (by omega) (Or.inl ht) (by omega) (by omega)) (H.u38 b)
    · rw [H.avb]
      exact thr64_q837l (W0x b).2.1 (nSA1 hPc htw hPo (c := 0x48) (k := 8) (by omega) (by omega)
        (by omega) (by omega) (by omega)) (u64_w64_q837l (ctxRwT b 0x48 8 (by omega)))
  -- the final memory's relation to the entry memory
  have mlF : Q812CF4.ML (mSecOut p (fun i => i = 0#5) (s false)).mem (Mf false) (Mf true) := by
    show Q812CF4.ML _ (tMf (tM6 (tM3 tl (Mt false) a.P W) a.P p.st.secret) a.P)
      (tMf (tM6 (tM3 tl (Mt true) a.P W) a.P p.st.secret) a.P)
    unfold tMf tM6 tM3 tM2
    split
    · exact ML.w64 (ML.w64 (ML.w64 (ML.w64 (ML.w32 (ML.w64 (ML.w64 (ML.w64 (ML.w64 (ML.w64
        H.ml _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _
    · exact ML.w64 (ML.w64 (ML.w64 (ML.w64 (ML.w32 (ML.w64 (ML.w64 (ML.w64 (ML.w64 (ML.w64
        H.ml _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _
  refine slowFin c p.st.secret a rs' hring hc0 hT' (fun b j hj => ?_) q0
    (fun b x hx => ⟨((W0f b).1.perm x).trans (H.pv b x hx).1,
      ((W0f b).1.vm x).trans (H.pv b x hx).2⟩)
    (fun b x hx => ?_) (by rw [eI]; exact H.nreg) H.nfp H.nfz
    (fun x => ((W0f false).1.perm x).trans ((H.pe x).trans ((W0f true).1.perm x).symm))
    (fun x => ((W0f false).1.vm x).trans ((H.ve x).trans ((W0f true).1.vm x).symm))
    mlF H.os H.osf H.ph (by rw [eI]; exact H.gr) (by rw [eI]; exact H.new) (fun b => ?_)
    (fun b => ?_) (fun b => ?_) (fun b => ⟨zA b, zA8 b⟩)
  · -- the registers
    by_cases j19 : j = 19#5
    · subst j19; rw [q19 b, frf b 0x10 (by omega)]; exact H.fr19 b
    by_cases j20 : j = 20#5
    · subst j20; rw [q20 b, e18, frf b 0x18 (by omega), ← e18]; exact H.fr20 b
    by_cases j21 : j = 21#5
    · subst j21; rw [q21 b, fr6 b 0x20 (by omega)]; exact H.fr21 b
    by_cases j22 : j = 22#5
    · subst j22; rw [q22 b, e28, fr6 b 0x28 (by omega), ← e28]; exact H.fr22 b
    by_cases j23 : j = 23#5
    · subst j23; rw [q23 b, fr6 b 0x30 (by omega)]; exact H.fr23 b
    by_cases j24 : j = 24#5
    · subst j24; rw [q24 b, e38, fr6 b 0x38 (by omega), ← e38]; exact H.fr24 b
    by_cases j29 : j = 29#5
    · subst j29; rw [q29 b, e0, frf b 0 (by omega), ← e0]; exact H.fr29 b
    by_cases j30 : j = 30#5
    · subst j30; rw [q30 b]; exact (c.x30 b).symm
    have t19 : j.toNat ≠ 19 := fun h => j19 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    have t20 : j.toNat ≠ 20 := fun h => j20 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    have t21 : j.toNat ≠ 21 := fun h => j21 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    have t22 : j.toNat ≠ 22 := fun h => j22 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    have t23 : j.toNat ≠ 23 := fun h => j23 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    have t24 : j.toNat ≠ 24 := fun h => j24 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    have h25 : 25 ≤ j.toNat := by omega
    have n0 : j ≠ 0#5 := fun e => by subst e; simp at hj
    have n1 : j ≠ 1#5 := fun e => by subst e; simp at hj
    have n2 : j ≠ 2#5 := fun e => by subst e; simp at hj
    rw [qhi b j h25 j29 j30, hv' b j n0 n1 n2, hhi b j h25 j29 j30]
  · -- the bytes
    refine ((W0f b).1.rd x (fun hs => ?_)).trans (H.rd b x ?_)
    · rcases sa0_cls hPo hs with h | h | h
      · exact hx (Or.inr (Or.inl (ctxMut_static h)))
      · exact hx (Or.inr (Or.inr (Or.inl h)))
      · exact hx (Or.inr (Or.inr (Or.inr (pN x h))))
    · rintro (h | h | h)
      · exact hx (Or.inl h)
      · exact hx (Or.inr (Or.inl (ctxMut_static h)))
      · exact hx (Or.inr (Or.inr (Or.inr h)))
  · obtain ⟨ivs, h1, h2, h3⟩ := H.mg b
    exact ⟨ivs, h1, h2, fun x hx => h3 x (by rw [(W0f b).1.perm x] at hx; exact hx)⟩
  · rw [eI]
    intro i hi
    rw [(hT' b).mem]
    exact (lazy_congr ((W0f b).1.vm _)).trans (H.lz b i hi)
  · rw [eI]
    obtain ⟨hsi1, hb1⟩ := npBody hsi (c.mb_q837l b) hring hc0 hinit (hNP b)
    refine carveBody hsi1 hb1 hring (by show 0 < 101; omega) (s := T b) rfl
      (fun x => ?_) (fun x h1 h2 => ?_) ?_ ?_
    · show (T b).mem.perm x = (Mx b).perm x ∧ (T b).mem.vmMeta x = (Mx b).vmMeta x
      rw [(hT' b).mem]
      exact ⟨((WF b).perm x).trans ((WX b).perm x).symm, ((WF b).vm x).trans ((WX b).vm x).symm⟩
    · show (T b).mem.read8 x = (Mx b).read8 x
      rw [(hT' b).mem]
      exact ((WF b).rd x h1).trans ((WX b).rd x h1).symm
    · rw [(hT' b).mem]; exact cf18 b
    · rw [(hT' b).mem]; exact cf20 b

end

end Q812AM3
end

theorem solution : type_of% @Q812AM3.slowTail_q837l_oai := @Q812AM3.slowTail_q837l_oai
