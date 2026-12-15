-- Prove2me | solution 1 for ChachaPolyCt.minv_mallocOk_v4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T02:45:07.116159+00:00
-- url     : https://prove2.me/submissions/ed705945-396d-443a-8893-2b5ffd2e7eb7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Std.Tactic.BVDecide
import Theorems.hex_56.hex_57.Thm_Arm64Ct_treach_step
import Theorems.hex_20.hex_48.Thm_Arm64Ct_ctCallOut_of_treach
import Theorems.hex_6d.hex_24.Thm_Arm64Ct_runTo_of_reaches
import Theorems.hex_c3.hex_18.Thm_Arm64Ct_runTo_stop
import Theorems.hex_3d.hex_b3.Thm_Arm64Ct_lowEq_refl
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Theorems.hex_00.hex_d1.Thm_ChachaPolyCt_minv_mallocImplZOk_nested_v4
section
section
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

/-! ## Instruction fetch from `ImageLoaded` -/

theorem len_fileBytes (o n : Nat) : (fileBytes o n).length = n := by
  simp [fileBytes]

theorem getD_fileBytes (o n i : Nat) (h : i < n) :
    (fileBytes o n).getD i 0#8 = scriptElfAt (o + i) := by
  unfold fileBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

/-- The code segment as `m` holds it. -/
def Code (m : Memory) : Prop :=
  ∀ i, i < 0xe000 → m.perm (0x1001000#64 + BitVec.ofNat 64 i) = some ⟨true, false, true⟩ ∧
    m.read8 (0x1001000#64 + BitVec.ofNat 64 i) = scriptElfAt i

theorem code_of_loaded {s : State} (h : ImageLoaded s) : Code s.mem := by
  intro i hi
  have hr : (scriptImg.segments[1]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[1]'(by decide +kernel)).bytes = fileBytes 0 0xe000 := rfl
  have := h.1 _ hr rfl i (by rw [hb, len_fileBytes]; exact hi)
  refine ⟨this.1, ?_⟩
  rw [hb, getD_fileBytes _ _ _ hi, Nat.zero_add] at this
  exact this.2.2

/-- The instruction word at file offset `o` of the code segment. -/
def word (o : Nat) : BitVec 32 :=
  scriptElfAt (o + 3) ++ scriptElfAt (o + 2) ++ scriptElfAt (o + 1) ++ scriptElfAt o

end Q772

end
end

section
section
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

/-! ## `frame` and `bound` -/


end Q772

namespace Q772

end Q772

end
end

section
section
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q772

def Clean (tr : List Effect) : Prop := ∀ e ∈ tr, ctEffect? e = some e

def Good (S : Bool → State) : Prop :=
  ∀ b, Code (S b).mem ∧ (S b).status = .Running ∧ (S b).dit = true

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem clean_nil : Clean [] := fun _ h => (List.not_mem_nil h).elim

/-! ## Register-only and control-flow instructions -/

/-! ## Loads and stores -/

end Q772

end
end

section
section
/-!
# q772: common tools for the leaf contracts
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## What a leaf call keeps -/

end Q772

namespace Q772

end Q772

end
end

section
section
open Arm64 ChachaPolyCt

namespace Q772


end Q772

end
end

section
section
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

/-- Both runs enter a callee whose return address and stack pointer are those of the outer
call `s`: the callee's return is the outer call's return, and its nested run is the outer
call's. -/
theorem tail {Loaded Env : State → Prop} {Kept : State → State → Prop}
    {retSites : List (BitVec 64)} {Outer : BitVec 64 → Prop} {prog : Program}
    {Q : (Bool → State) → Prop}
    {entry : BitVec 64} {P W : Type} {Pre : P → State → Prop}
    {secIn : P → Secrets} {secOut : P → W → State → State → Secrets}
    {Post : P → W → State → State → Prop} {s T : Bool → State}
    (hc : Arm64Ct.CtCallOut Loaded Env Kept retSites Outer prog entry Pre secIn secOut Post)
    (p : P)
    (hpc : ∀ b, (T b).pc = entry) (hrun : ∀ b, (T b).status = .Running)
    (hil : ∀ b, Loaded (T b)) (hns : ∀ b, ¬ Arm64Ct.CallStop (T b) (T b))
    (hpre : ∀ b, Env (T b) ∧ (T b).dit = true ∧ (T b).sp.toNat % 16 = 0 ∧
      (T b).regs.read 30 ∈ retSites ∧ Pre p (T b))
    (hlow : Arm64Ct.LowEq (secIn p) (T false) (T true))
    (h30 : ∀ b, (T b).regs.read 30 = (s b).regs.read 30) (hsp : ∀ b, (T b).sp = (s b).sp)
    (h : ∀ (w : W) (U : Bool → State), (∀ b, Arm64Ct.CallStop (s b) (U b)) →
      (∀ b, Loaded (U b)) →
      Arm64Ct.LowEq (secOut p w (T false) (U false)) (U false) (U true) →
      (∀ b, Kept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ Post p w (T b) (U b)) → Q U) :
    Arm64Ct.TReach prog (fun b => Arm64Ct.NStop Outer (s b)) T Q := by
  obtain ⟨hrun1, hnest⟩ := hc
  obtain ⟨-, hall⟩ := hrun1 p (T false) (T true) (hpc false) (hrun false) (hil false)
    (hil true) (hns false) (hns true) (hpre false) (hpre true) hlow
  have hex : ∀ b, ∃ U tr, Arm64Ct.RunTo prog (Arm64Ct.CallStop (T b)) (T b) U tr := fun b =>
    Arm64Ct.runTo_of_reaches (hrun1 p (T b) (T b) (hpc b) (hrun b) (hil b) (hil b) (hns b)
      (hns b) (hpre b) (hpre b) (Arm64Ct.lowEq_refl _ _)).1
  obtain ⟨U0, tr0, r0⟩ := hex false
  obtain ⟨U1, tr1, r1⟩ := hex true
  obtain ⟨heq, hil0, hil1, w, hlowU, hp0, hp1⟩ := hall U0 U1 tr0 tr1 r0 r1
  let U : Bool → State := fun b => if b then U1 else U0
  let trs : Bool → List Effect := fun b => if b then tr1 else tr0
  have rU : ∀ b, Arm64Ct.RunTo prog (Arm64Ct.CallStop (T b)) (T b) (U b) (trs b) := by
    intro b; cases b
    · exact r0
    · exact r1
  have eC : ∀ b, Arm64Ct.CallStop (T b) = Arm64Ct.CallStop (s b) := by
    intro b; funext u; unfold Arm64Ct.CallStop; rw [h30 b, hsp b]
  have eN : ∀ b, Arm64Ct.NStop Outer (T b) = Arm64Ct.NStop Outer (s b) := by
    intro b; funext u; unfold Arm64Ct.NStop; rw [eC b, hsp b]
  refine ⟨trs, U, fun b => ?_, heq, h w U (fun b => ?_) (fun b => by cases b <;> assumption)
    hlowU (fun b => by cases b <;> assumption)⟩
  · have hn := hnest p (T b) (hpc b) (hrun b) (hil b) (hns b) (hpre b) (U b) (trs b) (rU b)
    show Arm64Ct.RunTo prog (Arm64Ct.NStop Outer (s b)) (T b) (U b) (trs b)
    rw [← eN b]; exact hn
  · rw [← eC b]; exact Arm64Ct.runTo_stop (rU b)

/-! ## Steps before the tail branch -/

theorem nns {t u : State} {pcv : BitVec 64} (hrun : u.status = .Running) (hpc : u.pc = pcv)
    (hra : (t.regs.read 30).toNat < 0x100b300) (hpv : 0x100b300 ≤ pcv.toNat)
    (hsp : u.sp.toNat ≤ t.sp.toNat) (hm : ¬ InMain pcv) : ¬ Arm64Ct.NStop InMain t u := by
  rintro ((⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h | h)
  · rw [hpc] at h1; rw [← h1] at hra; omega
  · rw [hrun] at h1; cases h1
  · rw [hrun] at h1; cases h1
  · omega
  · rw [hpc] at h; exact hm h

theorem ncs {u : State} {pcv : BitVec 64} (hrun : u.status = .Running) (hpc : u.pc = pcv)
    (hra : (u.regs.read 30).toNat < 0x100b300) (hpv : 0x100b300 ≤ pcv.toNat) :
    ¬ Arm64Ct.CallStop u u := by
  rintro (⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩)
  · rw [hpc] at h1; rw [← h1] at hra; omega
  · rw [hrun] at h1; cases h1
  · rw [hrun] at h1; cases h1

/-- One instruction of the prefix, the same in both runs. -/
theorem tst {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (f : Bool → State → State)
    (hdec : decode (Q772.word o) = some i) (hg : Q772.Good S) (hpc : ∀ b, (S b).pc = pcv)
    (hra : ∀ b, ((s b).regs.read 30).toNat < 0x100b300)
    (hsp : ∀ b, (S b).sp.toNat ≤ (s b).sp.toNat)
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (he : ∀ b, instEffects (S b) (f b (S b)) i = eff) (hc : Arm64Ct.Clean eff)
    (h : Arm64Ct.TReach (kernelProgram k) (fun b => Arm64Ct.NStop InMain (s b))
      (fun b => f b (S b)) Q)
    (ha : pcv = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : 0x100b300 ≤ pcv.toNat ∧ ¬ InMain pcv := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    Arm64Ct.TReach (kernelProgram k) (fun b => Arm64Ct.NStop InMain (s b)) S Q :=
  Arm64Ct.treach_step (base := 0x1001000#64) (code := scriptElfAt) (len := 0xe000)
    (by decide) (by decide) pcv o i eff f hdec ha ho h4 hi hg hpc
    (fun b => nns (hg b).2.1 (hpc b) (hra b) hpv.1 (hsp b) hpv.2) hx he hc h

/-! ## Return sites -/

theorem sites_all (e : BitVec 64) (h : (returnSites e).all (fun r => decide (r.toNat < 0x100b300)) = true) :
    ∀ r ∈ returnSites e, r.toNat < 0x100b300 := by
  intro r hr
  have := List.all_eq_true.mp h r hr
  simpa using this

theorem mallocSites_lt : ∀ r ∈ returnSites mallocAddr, r.toNat < 0x100b300 :=
  sites_all _ (by decide +kernel)

/-! ## A state with only its program counter changed -/

theorem lowEq_pc {S : Secrets} {s₁ s₂ : State} (h : Arm64Ct.LowEq S s₁ s₂) (x : BitVec 64) :
    Arm64Ct.LowEq S { s₁ with pc := x } { s₂ with pc := x } := by
  obtain ⟨a, b, c, d, e, f, g, hsp, _, rest⟩ := h
  exact ⟨a, b, c, d, e, f, g, hsp, rfl, rest⟩

/-! ## `malloc` -/

/-! ## `free` -/

/-! ## `realloc(NULL, n)`: the ten instructions before the tail branch -/

/-! ## The states of the prefix -/

/-! ## What the stack writes keep -/

/-! ## `realloc(NULL, n)` -/

end Q812W2

end
end

section
section
/-!
# q812: the `_v2` heap contracts from their stack-weakened (`_nested`) forms

The `_nested` contracts ask only `heapStackNeed - 256` stack bytes; `HeapCallPre` asks
`heapStackNeed`, so the `_v2` contracts follow by strengthening the precondition.
-/

open Arm64 ChachaPolyCt

namespace Q812Wk

/-- `CtCall` is antitone in its precondition. -/
theorem ctCall_pre_mono {Loaded Env : State → Prop} {Kept : State → State → Prop}
    {retSites : List (BitVec 64)} {Outer : BitVec 64 → Prop} {prog : Program} {entry : BitVec 64}
    {P : Type} {Pre Pre' : P → State → Prop} {secIn : P → Arm64Ct.Secrets}
    {secOut : P → State → State → Arm64Ct.Secrets} {Post : P → State → State → Prop}
    (h : Arm64Ct.CtCall Loaded Env Kept retSites Outer prog entry Pre secIn secOut Post)
    (hm : ∀ p s, Pre' p s → Pre p s) :
    Arm64Ct.CtCall Loaded Env Kept retSites Outer prog entry Pre' secIn secOut Post := by
  obtain ⟨hrun, hnest⟩ := h
  refine ⟨fun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_, fun p s h1 h2 h3 h4 h5 => ?_⟩
  · obtain ⟨e1, d1, a1, r1, q1⟩ := h7
    obtain ⟨e2, d2, a2, r2, q2⟩ := h8
    exact hrun p s₁ s₂ h1 h2 h3 h4 h5 h6 ⟨e1, d1, a1, r1, hm _ _ q1⟩ ⟨e2, d2, a2, r2, hm _ _ q2⟩ h9
  · obtain ⟨e1, d1, a1, r1, q1⟩ := h5
    exact hnest p s h1 h2 h3 h4 ⟨e1, d1, a1, r1, hm _ _ q1⟩

theorem stackOk_weaken {lo : BitVec 64} {s : State} (h : StackOk lo heapStackNeed s) :
    StackOk lo (heapStackNeed - 256) s :=
  ⟨by have := h.1; omega, h.2.1, h.2.2⟩

end Q812Wk

end
end

section
section
/-!
# q812: `__libc_malloc_impl` over `MInv_v2` from the `MInvZ_v2` contract

`minv_mallocImplZOk_v2` has the same contract with the stronger postcondition `MInvZ_v2` (`MInv_v2`'s
conjuncts in one pure state, and `ZeroFresh`); dropping `ZeroFresh` gives `MInv_v2`.
-/

open Arm64 ChachaPolyCt

namespace Q812Z

/-- `CtCall` is monotone in its postcondition. -/
theorem ctCall_post_mono {Loaded Env : State → Prop} {Kept : State → State → Prop}
    {retSites : List (BitVec 64)} {Outer : BitVec 64 → Prop} {prog : Program} {entry : BitVec 64}
    {P : Type} {Pre : P → State → Prop} {secIn : P → Arm64Ct.Secrets}
    {secOut : P → State → State → Arm64Ct.Secrets} {Post Post' : P → State → State → Prop}
    (h : Arm64Ct.CtCall Loaded Env Kept retSites Outer prog entry Pre secIn secOut Post)
    (hm : ∀ p s₀ s, Post p s₀ s → Post' p s₀ s) :
    Arm64Ct.CtCall Loaded Env Kept retSites Outer prog entry Pre secIn secOut Post' := by
  obtain ⟨hrun, hnest⟩ := h
  refine ⟨fun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_, hnest⟩
  obtain ⟨hr, hall⟩ := hrun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨hr, fun s₁' s₂' tr₁ tr₂ r1 r2 => ?_⟩
  obtain ⟨he, hl1, hl2, w, hlow, ⟨k1, d1, p1⟩, ⟨k2, d2, p2⟩⟩ := hall s₁' s₂' tr₁ tr₂ r1 r2
  exact ⟨he, hl1, hl2, w, hlow, ⟨k1, d1, hm _ _ _ p1⟩, ⟨k2, d2, hm _ _ _ p2⟩⟩

end Q812Z

end
end

section
section
open ChachaPolyCt Arm64 Mng

set_option linter.unusedVariables false

namespace Q812Fr2

/-! ## Generic list and arithmetic facts -/

theorem nodup_map_inj {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: l, hn, a, b, ha, hb, hab => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
    · rw [ha', hb']
    · subst ha'; exact absurd (by rw [hab]; exact List.mem_map_of_mem hb') hn.1
    · subst hb'; exact absurd (by rw [← hab]; exact List.mem_map_of_mem ha') hn.1
    · exact nodup_map_inj hn.2 ha' hb' hab

theorem mul_succ_le {k i S : Nat} (h : k < i) : k * S + S ≤ i * S := by
  have := Nat.mul_le_mul_right S (show k + 1 ≤ i by omega)
  rw [Nat.succ_mul] at this; exact this

theorem slot_sep_nat {S k k' o r o' r' y : Nat} (h1 : 16 * o + r + 4 ≤ S)
    (h2 : 16 * o' + r' + 4 ≤ S) (hy1 : 16 + k * S + 16 * o ≤ y) (hy2 : y < 16 + k * S + 16 * o + r)
    (hy3 : 16 + k' * S + 16 * o' ≤ y) (hy4 : y < 16 + k' * S + 16 * o' + r') : k = k' := by
  rcases Nat.lt_trichotomy k k' with h | h | h
  · have := mul_succ_le (S := S) h; omega
  · exact h
  · have := mul_succ_le (S := S) h; omega

theorem slot_region_nat {S i k o r y : Nat} (h : 16 * o + r + 4 ≤ S) (hy1 : 12 + i * S ≤ y)
    (hy2 : y < 12 + i * S + S) (hk : k ≠ i) :
    ¬ (16 + k * S + 16 * o ≤ y ∧ y < 16 + k * S + 16 * o + r) := by
  rcases Nat.lt_or_gt_of_ne hk with h' | h'
  · have := mul_succ_le (S := S) h'; omega
  · have := mul_succ_le (S := S) h'; omega

theorem toNat_add_ofNat (G : BitVec 64) (x : Nat) (h : G.toNat + x < 2 ^ 64) :
    (G + BitVec.ofNat 64 x).toNat = G.toNat + x := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : x % 2 ^ 64 = x := Nat.mod_eq_of_lt (by omega)
  rw [this]; exact Nat.mod_eq_of_lt h

theorem add_ofNat_add (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  bv_omega

/-! ## Geometry of groups -/

/-- The footprint length of a group. -/
def fpLen (g : GroupDesc) : Nat := if 0 < g.mapPages then g.mapPages * 4096 else g.nestedBytes

/-- `a` lies in the footprint of `g`. -/
def InFp (g : GroupDesc) (a : BitVec 64) : Prop := InRange g.groupAddr (fpLen g) a

/-- The interior (offset in units, length) a slot status names. -/
def slotInt : SlotStatus → Option (Nat × Nat)
  | .userAlloc _ r o => some (o, r)
  | .nestedGroup _ r o => some (o, r)
  | .free _ => none

/-- `a` lies in the interior `[slot k + 16 o, + r)` of `g`. -/
def InSlotInt (g : GroupDesc) (k o r : Nat) (a : BitVec 64) : Prop :=
  g.groupAddr.toNat + (16 + k * g.stride + 16 * o) ≤ a.toNat ∧
    a.toNat < g.groupAddr.toNat + (16 + k * g.stride + 16 * o) + r

/-- `c` is a nested group in a slot of `p`. -/
def IsChild (st : MallocngState) (p c : GroupDesc) : Prop :=
  p ∈ st.groups ∧ c ∈ st.groups ∧ c.mapPages = 0 ∧ c.nestingDepth = p.nestingDepth + 1 ∧
  ∃ idx, ∃ h : idx < p.slots.length, ∃ off,
    p.slots[idx] = .nestedGroup c.groupId c.nestedBytes off ∧
    16 * off + c.nestedBytes + 4 ≤ p.stride ∧
    c.groupAddr = p.slotAddr idx + BitVec.ofNat 64 (16 * off)

inductive Anc (st : MallocngState) : GroupDesc → GroupDesc → Prop
  | child {p c : GroupDesc} : IsChild st p c → Anc st p c
  | step {p c h : GroupDesc} : IsChild st p c → Anc st c h → Anc st p h

theorem si_wf {st : MallocngState} (hsi : StateInv st) : ∀ g ∈ st.groups, GroupWf st g := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_ids {st : MallocngState} (hsi : StateInv st) : (st.groups.map GroupDesc.groupId).Nodup := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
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

theorem si_freeMeta {st : MallocngState} (hsi : StateInv st) :
    ∀ m ∈ st.freeMetaRing, m ≠ 0#64 ∧ ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots,
      m = ma.base + BitVec.ofNat 64 (24 + 40 * k) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem sizeClassUnits_pos : ∀ sc, sc < 48 → 1 ≤ sizeClassUnits sc := by decide

/-- Numeric facts of a well-formed group. -/
structure GFacts (g : GroupDesc) : Prop where
  stride : 16 ≤ g.stride
  len : g.slots.length = g.lastIdx + 1
  fp : 12 + (g.lastIdx + 1) * g.stride ≤ fpLen g
  top : 0 < g.mapPages → 16 + (g.lastIdx + 1) * g.stride ≤ fpLen g
  bound : g.groupAddr.toNat + fpLen g ≤ 2 ^ 48
  slot : ∀ k (hk : k < g.slots.length) o r, slotInt (g.slots[k]) = some (o, r) →
    16 * o + r + 4 ≤ g.stride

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
  rw [add_ofNat_add, toNat_add_ofNat]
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

theorem anc_fp {st : MallocngState} (hsi : StateInv st) {c h : GroupDesc} (hch : Anc st c h)
    {a : BitVec 64} (ha : InFp h a) : InFp c a := by
  induction hch with
  | child hc => exact fp_child hsi hc ha
  | step hc _ ih => exact fp_child hsi hc (ih ha)

theorem anc_trans {st : MallocngState} {p c h : GroupDesc} (hpc : Anc st p c) (hch : IsChild st c h) :
    Anc st p h := by
  induction hpc with
  | child hc => exact .step hc (.child hch)
  | step hc _ ih => exact .step hc (ih hch)

theorem slot_sep {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {k k' o r o' r' : Nat} (hk : k < g.slots.length) (hk' : k' < g.slots.length)
    (h1 : 16 * o + r + 4 ≤ g.stride) (h2 : 16 * o' + r' + 4 ≤ g.stride) {a : BitVec 64}
    (ha : InSlotInt g k o r a) (ha' : InSlotInt g k' o' r' a) : k = k' := by
  unfold InSlotInt at ha ha'
  exact slot_sep_nat (y := a.toNat - g.groupAddr.toNat) h1 h2 (by omega) (by omega) (by omega)
    (by omega)

theorem children_eq {st : MallocngState} (hsi : StateInv st) {p c₁ c₂ : GroupDesc}
    (h₁ : IsChild st p c₁) (h₂ : IsChild st p c₂) {a : BitVec 64} (ha₁ : InFp c₁ a)
    (ha₂ : InFp c₂ a) : c₁ = c₂ := by
  obtain ⟨i₁, hi₁, o₁, hs₁, hb₁, hiff₁⟩ := child_geom hsi h₁
  obtain ⟨i₂, hi₂, o₂, hs₂, hb₂, hiff₂⟩ := child_geom hsi h₂
  have := slot_sep hsi h₁.1 hi₁ hi₂ hb₁ hb₂ ((hiff₁ a).1 ha₁) ((hiff₂ a).1 ha₂)
  subst this
  rw [hs₁] at hs₂
  injection hs₂ with hid
  exact nodup_map_inj (si_ids hsi) h₁.2.1 h₂.2.1 hid

theorem anc_dec {st : MallocngState} {p h : GroupDesc} (hph : Anc st p h) :
    ∃ c, IsChild st p c ∧ (c = h ∨ Anc st c h) := by
  cases hph with
  | child hc => exact ⟨_, hc, .inl rfl⟩
  | step hc hch => exact ⟨_, hc, .inr hch⟩

theorem fp_top_eq {g : GroupDesc} (hp : 0 < g.mapPages) {a : BitVec 64} :
    InFp g a ↔ InRange g.groupAddr (g.mapPages * 4096) a := by
  unfold InFp fpLen; simp [hp]

theorem tri_step {st : MallocngState} (hsi : StateInv st) {a : BitVec 64} {g h : GroupDesc}
    (IH : ∀ g' h', g' ∈ st.groups → h' ∈ st.groups →
      g'.nestingDepth + h'.nestingDepth < g.nestingDepth + h.nestingDepth →
      InFp g' a → InFp h' a → g' = h' ∨ Anc st g' h' ∨ Anc st h' g')
    (hg : g ∈ st.groups) (hh : h ∈ st.groups) (h0 : h.mapPages = 0) (hga : InFp g a)
    (hha : InFp h a) : g = h ∨ Anc st g h ∨ Anc st h g := by
  obtain ⟨p, hp⟩ := parent_of hsi hh h0
  have hpa : InFp p a := fp_child hsi hp hha
  by_cases hgp : g = p
  · subst hgp; exact .inr (.inl (.child hp))
  rcases IH g p hg hp.1 (by have := hp.2.2.2.1; omega) hga hpa with h1 | h1 | h1
  · exact absurd h1 hgp
  · exact .inr (.inl (anc_trans h1 hp))
  · obtain ⟨c, hc, hcg⟩ := anc_dec h1
    have hca : InFp c a := by
      rcases hcg with rfl | hcg
      · exact hga
      · exact anc_fp hsi hcg hga
    have : c = h := children_eq hsi hc hp hca hha
    subst this
    rcases hcg with rfl | hcg
    · exact .inl rfl
    · exact .inr (.inr hcg)

theorem tri {st : MallocngState} {env : HeapEnv} {rs : List (BitVec 64 × Nat)} (hsi : StateInv st)
    (hsep : MSep env st rs) {a : BitVec 64} :
    ∀ n, ∀ g h, g ∈ st.groups → h ∈ st.groups → g.nestingDepth + h.nestingDepth < n →
      InFp g a → InFp h a → g = h ∨ Anc st g h ∨ Anc st h g := by
  intro n
  induction n with
  | zero => intro g h _ _ hlt; omega
  | succ n ih =>
    intro g h hg hh hlt hga hha
    have IH : ∀ g' h', g' ∈ st.groups → h' ∈ st.groups →
        g'.nestingDepth + h'.nestingDepth < g.nestingDepth + h.nestingDepth →
        InFp g' a → InFp h' a → g' = h' ∨ Anc st g' h' ∨ Anc st h' g' :=
      fun g' h' hg' hh' hl => ih g' h' hg' hh' (by omega)
    by_cases h0 : h.mapPages = 0
    · exact tri_step hsi IH hg hh h0 hga hha
    by_cases g0 : g.mapPages = 0
    · have IH' : ∀ g' h', g' ∈ st.groups → h' ∈ st.groups →
          g'.nestingDepth + h'.nestingDepth < h.nestingDepth + g.nestingDepth →
          InFp g' a → InFp h' a → g' = h' ∨ Anc st g' h' ∨ Anc st h' g' :=
        fun g' h' hg' hh' hl => IH g' h' hg' hh' (by omega)
      rcases tri_step hsi IH' hh hg g0 hha hga with h1 | h1 | h1
      · exact .inl h1.symm
      · exact .inr (.inr h1)
      · exact .inr (.inl h1)
    · left
      refine Classical.byContradiction fun hne => ?_
      have hid : g.groupId ≠ h.groupId := fun e => hne (nodup_map_inj (si_ids hsi) hg hh e)
      exact hsep.2.1 g hg h hh (by omega) (by omega) hid a ((fp_top_eq (by omega)).1 hga)
        ((fp_top_eq (by omega)).1 hha)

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

/-- `y` (an offset in `g`) lies in no slot interior of `g`. -/
def NIX (g : GroupDesc) (y : Nat) : Prop :=
  ∀ k (hk : k < g.slots.length) o r, slotInt (g.slots[k]) = some (o, r) →
    ¬ (16 + k * g.stride + 16 * o ≤ y ∧ y < 16 + k * g.stride + 16 * o + r)

theorem frame_noLive {st : MallocngState} {env : HeapEnv} {rs : List (BitVec 64 × Nat)} {L : Live}
    (hsi : StateInv st) (hsep : MSep env st rs) (habs : MAbs st L) {g : GroupDesc}
    (hg : g ∈ st.groups) {y : Nat} (hy : y < fpLen g) (hn : NIX g y) :
    ¬ InLive L (g.groupAddr + BitVec.ofNat 64 y) ∧ InTopGroup st (g.groupAddr + BitVec.ofNat 64 y) := by
  have F := gfacts (si_wf hsi g hg)
  have hyN : (g.groupAddr + BitVec.ofNat 64 y).toNat = g.groupAddr.toNat + y :=
    toNat_add_ofNat _ _ (by have := F.bound; omega)
  have hfp : InFp g (g.groupAddr + BitVec.ofNat 64 y) := by
    unfold InFp InRange; rw [hyN]; omega
  refine ⟨fun hl => ?_, fp_top hsi _ g hg (Nat.lt_succ_self _) hfp⟩
  obtain ⟨h, hh, j, hj, aid, req, off, hs, hb, hin⟩ := live_slot hsi habs hl
  have hfh := slotInt_fp hsi hh hj hb hin
  rcases tri hsi hsep _ g h hg hh (Nat.lt_succ_self _) hfp hfh with e | e | e
  · subst e
    refine hn j hj off req (by rw [hs]; rfl) ?_
    unfold InSlotInt at hin; rw [hyN] at hin; omega
  · obtain ⟨c, hc, hch⟩ := anc_dec e
    have hca : InFp c (g.groupAddr + BitVec.ofNat 64 y) := by
      rcases hch with rfl | hch
      · exact hfh
      · exact anc_fp hsi hch hfh
    obtain ⟨k, hk, o, hsk, hbk, hiff⟩ := child_geom hsi hc
    have := (hiff _).1 hca
    refine hn k hk o c.nestedBytes (by rw [hsk]; rfl) ?_
    unfold InSlotInt at this; rw [hyN] at this; omega
  · obtain ⟨c, hc, hcg⟩ := anc_dec e
    have hca : InFp c (g.groupAddr + BitVec.ofNat 64 y) := by
      rcases hcg with rfl | hcg
      · exact hfp
      · exact anc_fp hsi hcg hfp
    obtain ⟨k, hk, o, hsk, hbk, hiff⟩ := child_geom hsi hc
    have hkj := slot_sep hsi hh hk hj hbk hb ((hiff _).1 hca) hin
    subst hkj
    rw [hs] at hsk; cases hsk


/-! ## Memory transfer -/

/-- Permissions and VM metadata agree. -/
def PV (m m' : Memory) : Prop := ∀ a, m'.perm a = m.perm a ∧ m'.vmMeta a = m.vmMeta a

theorem metaReadable_eq {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.metaReadable a = m.metaReadable a := by
  unfold Mem.vmMeta at h; unfold Mem.metaReadable
  rcases hc : m.cells a with _ | ⟨_ | ⟨p, v⟩, b⟩ <;>
    rcases hc' : m'.cells a with _ | ⟨_ | ⟨p', v'⟩, b'⟩ <;> simp_all

theorem isRw_tr {m m' : Memory} (hp : PV m m') {a : BitVec 64} (h : IsRw m a) : IsRw m' a := by
  unfold IsRw at *; rw [(hp a).1, metaReadable_eq (hp a).2]; exact h

theorem isReadable_tr {m m' : Memory} (hp : PV m m') {a : BitVec 64} (h : IsReadable m a) :
    IsReadable m' a := by
  unfold IsReadable at *; rw [(hp a).1, metaReadable_eq (hp a).2]; exact h

theorem rwAt_tr {m m' : Memory} (hp : PV m m') {a : BitVec 64} {n : Nat} (h : RwAt m a n) :
    RwAt m' a n := fun i hi => isRw_tr hp (h i hi)

theorem bytesAt_tr {m m' : Memory} (hp : PV m m') {P : BitVec 64 → Prop}
    (hP : ∀ a, P a → m'.read8 a = m.read8 a) {a : BitVec 64} {bs : List (BitVec 8)}
    (h : ∀ i < bs.length, P (a + BitVec.ofNat 64 i)) (hb : BytesAt m a bs) : BytesAt m' a bs := by
  intro i hi
  obtain ⟨h1, h2⟩ := hb i hi
  exact ⟨isRw_tr hp h1, by rw [hP _ (h i hi)]; exact h2⟩

theorem bytesAt_off {m m' : Memory} (hp : PV m m') (G : BitVec 64) {Q : Nat → Prop}
    (hQ : ∀ y, Q y → m'.read8 (G + BitVec.ofNat 64 y) = m.read8 (G + BitVec.ofNat 64 y))
    (x : Nat) {bs : List (BitVec 8)} (h : ∀ i < bs.length, Q (x + i))
    (hb : BytesAt m (G + BitVec.ofNat 64 x) bs) : BytesAt m' (G + BitVec.ofNat 64 x) bs :=
  bytesAt_tr hp (P := fun a => ∃ y, Q y ∧ a = G + BitVec.ofNat 64 y)
    (fun a ⟨y, hy, e⟩ => e ▸ hQ y hy) (fun i hi => ⟨x + i, h i hi, add_ofNat_add _ _ _⟩) hb

theorem bytesAt_off0 {m m' : Memory} (hp : PV m m') (G : BitVec 64) {Q : Nat → Prop}
    (hQ : ∀ y, Q y → m'.read8 (G + BitVec.ofNat 64 y) = m.read8 (G + BitVec.ofNat 64 y))
    {bs : List (BitVec 8)} (h : ∀ i < bs.length, Q i)
    (hb : BytesAt m G bs) : BytesAt m' G bs :=
  bytesAt_tr hp (P := fun a => ∃ y, Q y ∧ a = G + BitVec.ofNat 64 y)
    (fun a ⟨y, hy, e⟩ => e ▸ hQ y hy) (fun i hi => ⟨i, h i hi, rfl⟩) hb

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

theorem len_leBytes64 (v : BitVec 64) : (leBytes64 v).length = 8 := rfl
theorem len_leBytes32 (v : BitVec 32) : (leBytes32 v).length = 4 := rfl
theorem len_leBytes16 (v : BitVec 16) : (leBytes16 v).length = 2 := rfl

/-! ## Groups in memory -/

/-- `y` lies in slot `idx`'s region `[12 + idx S, 12 + (idx + 1) S)` outside its interior. -/
def SR (g : GroupDesc) (idx : Nat) (sl : SlotStatus) (y : Nat) : Prop :=
  12 + idx * g.stride ≤ y ∧ y < 12 + idx * g.stride + g.stride ∧
    ∀ o r, slotInt sl = some (o, r) →
      ¬ (16 + idx * g.stride + 16 * o ≤ y ∧ y < 16 + idx * g.stride + 16 * o + r)

theorem SR_nix {g : GroupDesc} (F : GFacts g) {idx : Nat} (hidx : idx < g.slots.length) {y : Nat}
    (h : SR g idx (g.slots[idx]) y) : y < fpLen g ∧ NIX g y := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_⟩
  · have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by have := F.len; omega)
    have := F.fp; omega
  · intro k hk o r hs
    by_cases hki : k = idx
    · subst hki; exact h3 o r hs
    · exact slot_region_nat (F.slot k hk o r hs) h1 h2 hki

theorem nix_lt12 {g : GroupDesc} {y : Nat} (hy : y < 12) : NIX g y := by
  intro k hk o r _ h; omega

theorem nix_end {g : GroupDesc} (F : GFacts g) : NIX g (12 + (g.lastIdx + 1) * g.stride) := by
  intro k hk o r hs h
  have := F.slot k hk o r hs
  have := mul_succ_le (S := g.stride) (show k < g.lastIdx + 1 by have := F.len; omega)
  omega

theorem sa_sub4 (g : GroupDesc) (idx : Nat) :
    g.slotAddr idx - 4#64 = g.groupAddr + BitVec.ofNat 64 (12 + idx * g.stride) := by
  unfold GroupDesc.slotAddr; bv_omega

theorem sa_off_sub4 (g : GroupDesc) (idx o : Nat) :
    g.slotAddr idx + BitVec.ofNat 64 (16 * o) - 4#64 =
      g.groupAddr + BitVec.ofNat 64 (12 + idx * g.stride + 16 * o) := by
  unfold GroupDesc.slotAddr; bv_omega

theorem sa_off (g : GroupDesc) (idx x : Nat) :
    g.slotAddr idx + BitVec.ofNat 64 x = g.groupAddr + BitVec.ofNat 64 (16 + idx * g.stride + x) := by
  unfold GroupDesc.slotAddr; rw [add_ofNat_add]

theorem se_sub5 (g : GroupDesc) (idx : Nat) :
    g.slotEndAddr idx - 5#64 = g.groupAddr + BitVec.ofNat 64 (7 + idx * g.stride + g.stride) := by
  unfold GroupDesc.slotEndAddr; rw [Nat.succ_mul]; bv_omega

theorem prefix_tr {m m' : Memory} (hp : PV m m') {g : GroupDesc} {idx o : Nat}
    (ho : 16 * o + 4 ≤ g.stride) {hdr : List (BitVec 8)} (hlen : hdr.length = 4)
    (hb : ∀ y, 12 + idx * g.stride ≤ y → y < 16 + idx * g.stride + 16 * o →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y))
    (h : SlotPrefixRep m (g.slotAddr idx) o hdr) : SlotPrefixRep m' (g.slotAddr idx) o hdr := by
  have hb' : ∀ y, (12 + idx * g.stride ≤ y ∧ y < 16 + idx * g.stride + 16 * o) →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y) :=
    fun y hy => hb y hy.1 hy.2
  unfold SlotPrefixRep at *
  split
  · rename_i h0
    rw [if_pos h0, sa_sub4] at h; rw [sa_sub4]
    exact bytesAt_off hp _ hb' _ (fun i hi => by rw [hlen] at hi; omega) h
  · rename_i h0
    rw [if_neg h0, sa_sub4, sa_off_sub4] at h; rw [sa_sub4, sa_off_sub4]
    exact ⟨bytesAt_off hp _ hb' _ (fun i hi => by simp [len_leBytes16] at hi; omega) h.1,
      bytesAt_off hp _ hb' _ (fun i hi => by rw [hlen] at hi; omega) h.2⟩

theorem suffix_tr {m m' : Memory} (hp : PV m m') {g : GroupDesc} {idx o r : Nat}
    (hor : 16 * o + r + 4 ≤ g.stride)
    (hb : ∀ y, 16 + idx * g.stride + (16 * o + r) ≤ y → y < 12 + idx * g.stride + g.stride →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y))
    (h : SlotSuffixRep m (g.slotAddr idx + BitVec.ofNat 64 (16 * o + r)) (g.slotEndAddr idx)
      ((g.stride - 4) - (16 * o + r))) :
    SlotSuffixRep m' (g.slotAddr idx + BitVec.ofNat 64 (16 * o + r)) (g.slotEndAddr idx)
      ((g.stride - 4) - (16 * o + r)) := by
  have hb' : ∀ y, (16 + idx * g.stride + (16 * o + r) ≤ y ∧ y < 12 + idx * g.stride + g.stride) →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y) :=
    fun y hy => hb y hy.1 hy.2
  unfold SlotSuffixRep at *
  rw [sa_off, se_sub5] at *
  split
  · trivial
  · rename_i h0; rw [if_neg h0] at h
    split
    · rename_i h1; rw [if_pos h1] at h
      exact bytesAt_off hp _ hb' _ (fun i hi => by simp at hi; omega) h
    · rename_i h1; rw [if_neg h1] at h
      split
      · rename_i h2; rw [if_pos h2] at h
        exact bytesAt_off hp _ hb' _ (fun i hi => by simp [len_leBytes32] at hi; omega) h
      · rename_i h2; rw [if_neg h2] at h
        exact ⟨bytesAt_off hp _ hb' _ (fun i hi => by simp at hi; omega) h.1,
          bytesAt_off hp _ hb' _ (fun i hi => by simp [len_leBytes32] at hi; omega) h.2⟩


theorem slotRep_tr {m m' : Memory} (hp : PV m m') {g : GroupDesc} (F : GFacts g) {idx : Nat}
    (hidx : idx < g.slots.length)
    (hb : ∀ y, SR g idx (g.slots[idx]) y →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y))
    (h : SlotRep m g (g.slots[idx]) idx) : SlotRep m' g (g.slots[idx]) idx := by
  have hbnd := F.slot idx hidx
  have hS := F.stride
  generalize g.slots[idx] = sl at hb h hbnd ⊢
  cases sl with
  | free hdr =>
    cases hdr with
    | none =>
      dsimp only [SlotRep] at h ⊢; rw [sa_sub4] at *
      exact bytesAt_off hp _ hb _ (fun i hi => ⟨by omega, by simp at hi; omega,
        fun o r hs => by simp [slotInt] at hs⟩) h
    | some p =>
      obtain ⟨b3, off16⟩ := p
      dsimp only [SlotRep] at h ⊢; rw [sa_sub4] at *
      exact bytesAt_off hp _ hb _ (fun i hi => ⟨by omega, by simp [len_leBytes16] at hi; omega,
        fun o r hs => by simp [slotInt] at hs⟩) h
  | userAlloc aid req off =>
    have hor := hbnd off req rfl
    dsimp only [SlotRep] at h ⊢
    refine ⟨prefix_tr hp (by omega) (by simp [ibHeaderBytes, len_leBytes16])
      (fun y h1 h2 => hb y ⟨h1, by omega, fun o r hs hc => ?_⟩) h.1,
      suffix_tr hp hor (fun y h1 h2 => hb y ⟨by omega, h2, fun o r hs hc => ?_⟩) h.2⟩
    · simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; omega
    · simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; omega
  | nestedGroup cid preq off =>
    have hor := hbnd off preq rfl
    dsimp only [SlotRep] at h ⊢
    refine ⟨prefix_tr hp (by omega) (by simp [len_leBytes16])
      (fun y h1 h2 => hb y ⟨h1, by omega, fun o r hs hc => ?_⟩) h.1,
      suffix_tr hp hor (fun y h1 h2 => hb y ⟨by omega, h2, fun o r hs hc => ?_⟩) h.2⟩
    · simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; omega
    · simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; omega

theorem groupRep_tr {m m' : Memory} (hp : PV m m') {g : GroupDesc} (F : GFacts g)
    (hb : ∀ y, y < fpLen g → NIX g y →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y))
    (hm : ∀ y, y < 40 →
      m'.read8 (g.metaAddr + BitVec.ofNat 64 y) = m.read8 (g.metaAddr + BitVec.ofNat 64 y))
    (h : GroupRep m g) : GroupRep m' g := by
  dsimp only [GroupRep] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have hb' : ∀ y, (y < fpLen g ∧ NIX g y) →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y) :=
    fun y hy => hb y hy.1 hy.2
  have hfp := F.fp
  have hS := F.stride
  refine ⟨bytesAt_off0 hp _ hm (fun i hi => by rw [len_leBytes64] at hi; omega) h1,
    bytesAt_off hp _ hm 8 (fun i hi => by rw [len_leBytes64] at hi; omega) h2,
    bytesAt_off hp _ hm 16 (fun i hi => by rw [len_leBytes64] at hi; omega) h3,
    bytesAt_off hp _ hm 24 (fun i hi => by rw [len_leBytes32] at hi; omega) h4,
    bytesAt_off hp _ hm 28 (fun i hi => by rw [len_leBytes32] at hi; omega) h5,
    bytesAt_off hp _ hm 32 (fun i hi => by rw [len_leBytes64] at hi; omega) h6,
    bytesAt_off0 hp _ hb' (fun i hi => by
      rw [len_leBytes64] at hi; exact ⟨by omega, nix_lt12 (by omega)⟩) h7,
    isRw_tr hp h8, ?_, rwAt_tr hp h10, ?_, ?_, ?_⟩
  · rw [hb 8 (by omega) (nix_lt12 (by omega))]; exact h9
  · intro idx hidx
    exact slotRep_tr hp F hidx (fun y hy => hb y (SR_nix F hidx hy).1 (SR_nix F hidx hy).2)
      (h11 idx hidx)
  · intro hpos
    obtain ⟨e1, e2⟩ := h12 hpos
    refine ⟨bytesAt_off hp _ hb' _ (fun i hi => ?_) e1, rwAt_tr hp e2⟩
    simp at hi; subst hi; simp only [Nat.add_zero]
    exact ⟨by have := F.top hpos; omega, nix_end F⟩
  · intro h0 hlt
    refine bytesAt_off hp _ hb' _ (fun i hi => ?_) (h13 h0 hlt)
    simp at hi; subst hi; simp only [Nat.add_zero]
    have : fpLen g = g.nestedBytes := by unfold fpLen; simp [h0]
    exact ⟨by omega, nix_end F⟩


/-! ## The context and `meta` areas -/

theorem ctxRep_tr {m m' : Memory} (hp : PV m m') {st : MallocngState}
    (hs : ∀ a, HeapStatic a → m'.read8 a = m.read8 a) (h : CtxRep m st) : CtxRep m' st := by
  dsimp only [CtxRep] at h ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20⟩ := h
  refine ⟨bytesAt_tr hp hs ?_ c1, bytesAt_tr hp hs ?_ c2, bytesAt_tr hp hs ?_ c3,
    bytesAt_tr hp hs ?_ c4, bytesAt_tr hp hs ?_ c5, bytesAt_tr hp hs ?_ c6, bytesAt_tr hp hs ?_ c7,
    bytesAt_tr hp hs ?_ c8, bytesAt_tr hp hs ?_ c9, bytesAt_tr hp hs ?_ c10,
    bytesAt_tr hp hs ?_ c11, fun sc hsc => bytesAt_tr hp hs ?_ (c12 sc hsc),
    fun sc hsc => bytesAt_tr hp hs ?_ (c13 sc hsc), fun sc hsc => bytesAt_tr hp hs ?_ (c14 sc hsc),
    fun sc hsc => bytesAt_tr hp hs ?_ (c15 sc hsc), bytesAt_tr hp hs ?_ c16,
    bytesAt_tr hp hs ?_ c17, bytesAt_tr hp hs ?_ c18, bytesAt_tr hp hs ?_ c19,
    bytesAt_tr hp hs ?_ c20⟩
  all_goals
    intro i hi
    simp only [len_leBytes64, len_leBytes32, List.length_cons, List.length_nil,
      List.length_replicate] at hi
    simp only [HeapStatic, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr]
    bv_omega

theorem inMeta_of {st : MallocngState} (hsi : StateInv st) {ma : MetaAreaDesc}
    (hma : ma ∈ st.metaAreas) {y : Nat} (hy : y < 4096) :
    InMetaArea st (ma.base + BitVec.ofNat 64 y) := by
  refine ⟨ma, hma, ?_⟩
  have := (si_metaAreas hsi ma hma).2.2.2.1
  unfold PURE_USER_VA_LIMIT at this
  unfold InRange; rw [toNat_add_ofNat _ _ (by omega)]; omega

theorem metaAreaRep_tr {m m' : Memory} (hp : PV m m') {st : MallocngState} (hsi : StateInv st)
    (hmeta : ∀ a, InMetaArea st a → m'.read8 a = m.read8 a) {ma : MetaAreaDesc}
    (hma : ma ∈ st.metaAreas) (h : MetaAreaRep m st.secret ma) : MetaAreaRep m' st.secret ma := by
  have hQ : ∀ y, y < 4096 →
      m'.read8 (ma.base + BitVec.ofNat 64 y) = m.read8 (ma.base + BitVec.ofNat 64 y) :=
    fun y hy => hmeta _ (inMeta_of hsi hma hy)
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨rwAt_tr hp h1, bytesAt_off0 hp _ hQ (fun i hi => by rw [len_leBytes64] at hi; omega) h2,
    fun hn => bytesAt_off hp _ hQ 8 (fun i hi => by rw [len_leBytes64] at hi; omega) (h3 hn),
    bytesAt_off hp _ hQ 16 (fun i hi => by rw [len_leBytes32] at hi; omega) h4⟩

theorem freeMetaRep_tr {m m' : Memory} (hp : PV m m') {st : MallocngState} (hsi : StateInv st)
    (hmeta : ∀ a, InMetaArea st a → m'.read8 a = m.read8 a) {x : BitVec 64}
    (hx : x ∈ st.freeMetaRing) {i : Nat} (h : FreeMetaRep m st.freeMetaRing i x) :
    FreeMetaRep m' st.freeMetaRing i x := by
  obtain ⟨_, ma, hma, k, hk, rfl⟩ := si_freeMeta hsi x hx
  have hc := (si_metaAreas hsi ma hma).2.2.2.2
  unfold META_AREA_NSLOTS at hc
  have hQ : ∀ y, y < 4096 →
      m'.read8 (ma.base + BitVec.ofNat 64 y) = m.read8 (ma.base + BitVec.ofNat 64 y) :=
    fun y hy => hmeta _ (inMeta_of hsi hma hy)
  obtain ⟨h1, h2⟩ := h
  rw [add_ofNat_add] at h2
  refine ⟨bytesAt_off hp _ hQ _ (fun i hi => by rw [len_leBytes64] at hi; omega) h1, ?_⟩
  rw [add_ofNat_add]
  exact bytesAt_off hp _ hQ _ (fun i hi => by rw [len_leBytes64] at hi; omega) h2

/-! ## The `auxv` clauses -/

theorem auxv_clause_tr {m m' : Memory} (C : BitVec 64 → Nat → Prop) (D : Nat → Prop)
    (auxv : BitVec 64) (len : Nat)
    (hlibc : readLe m' (libcAddr + 8#64) 8 = readLe m (libcAddr + 8#64) 8)
    (x1 : readLe m (libcAddr + 8#64) 8 = auxv.toNat)
    (x4 : readLe m (auxv + BitVec.ofNat 64 (16 * len)) 8 = 0)
    (hr : ∀ y, y + 8 ≤ 16 * (len + 1) →
      readLe m' (auxv + BitVec.ofNat 64 y) 8 = readLe m (auxv + BitVec.ofNat 64 y) 8)
    (H : ∀ (auxv : BitVec 64) (k rnd : Nat), readLe m (libcAddr + 8#64) 8 = auxv.toNat →
      (∀ i < k, readLe m (auxv + BitVec.ofNat 64 (16 * i)) 8 ≠ 0) →
      C auxv k ∧ (readLe m (auxv + BitVec.ofNat 64 (16 * k)) 8 = 25 →
        readLe m (auxv + BitVec.ofNat 64 (16 * k + 8)) 8 = rnd → D rnd)) :
    ∀ (auxv : BitVec 64) (k rnd : Nat), readLe m' (libcAddr + 8#64) 8 = auxv.toNat →
      (∀ i < k, readLe m' (auxv + BitVec.ofNat 64 (16 * i)) 8 ≠ 0) →
      C auxv k ∧ (readLe m' (auxv + BitVec.ofNat 64 (16 * k)) 8 = 25 →
        readLe m' (auxv + BitVec.ofNat 64 (16 * k + 8)) 8 = rnd → D rnd) := by
  intro auxv' k rnd h1 h2
  have hav : auxv' = auxv := BitVec.eq_of_toNat_eq (by rw [← h1, hlibc, x1])
  subst hav
  have hk : k ≤ len := by
    refine Nat.le_of_not_lt (fun hlt => h2 len hlt ?_)
    rw [hr _ (by omega)]; exact x4
  have h2' : ∀ i < k, readLe m (auxv' + BitVec.ofNat 64 (16 * i)) 8 ≠ 0 := by
    intro i hi; rw [← hr _ (by omega)]; exact h2 i hi
  obtain ⟨c1, c2⟩ := H auxv' k rnd x1 h2'
  refine ⟨c1, fun h3 h4 => c2 ?_ ?_⟩
  · rw [← hr _ (by omega)]; exact h3
  · rw [← hr _ (by omega)]; exact h4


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
end

section
section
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

/-- `MExtra3` depends on memory only through permissions and `isAnon`. -/
theorem mextra3_mem {env : HeapEnv} {s s' : State} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} (hx : MExtra3 env s st rs)
    (hp : ∀ a, s'.mem.perm a = s.mem.perm a) (ha : ∀ a, s'.mem.isAnon a = s.mem.isAnon a) :
    MExtra3 env s' st rs := by
  obtain ⟨x1, x2, x3, x4, x5⟩ := hx
  refine ⟨fun g hg hm i hi => ?_, fun a h => ?_, x3, fun a h => ?_, x5⟩
  · rw [ha]; exact x1 g hg hm i hi
  · rw [hp]; exact x2 a h
  · rw [hp]; exact x4 a h

/-- `MExtra3` under a memory change keeping permissions and VM metadata. -/
theorem mextra3_pv {env : HeapEnv} {s s' : State} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} (hx : MExtra3 env s st rs)
    (hpv : ∀ a, s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a) :
    MExtra3 env s' st rs :=
  mextra3_mem hx (fun a => (hpv a).1) (fun a => isAnon_congr (hpv a).2)

/-- `MExtra3` under `HeapFrame` (same pure state). -/
theorem mextra3_frame {env : HeapEnv} {L : Live} {s s' : State} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} (hx : MExtra3 env s st rs) (hF : HeapFrame env L s s') :
    MExtra3 env s' st rs :=
  mextra3_pv hx hF.1

/-! ## `MExtra3` under pure-state changes -/

end Q812X3

end
end

section
section
/-!
# q812: generic facts about `MInv_v4` and `AvailNotLazy`

Transfers between `MInv_v4`/`MInvZ_v4` and `MInv_v3`/`MInvZ_v3`, and preservation of `AvailNotLazy`
under memory changes that keep VM metadata (or only clear `lazyFree`), under `HeapFrame`, and under
pure-state changes that keep `availMetaAreas` and `availMetaAreaBrk`.
-/

open ChachaPolyCt Arm64 Mng

namespace Q812X4

/-! ## Unpacking and packing -/

theorem z_to_v4 {env : HeapEnv} {L : Live} {R b n t : Nat} {p : BitVec 64} {req : Nat} {s : State}
    (h : MInvZ_v4 env L R b n t p req s) : MInv_v4 env L R b n t s := by
  obtain ⟨st, rs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -⟩ := h
  exact ⟨st, rs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-! ## `isLazyFree` is a function of `vmMeta` -/

theorem isLazyFree_eq (m : Memory) (a : BitVec 64) :
    m.isLazyFree a = match m.vmMeta a with
      | some v => v.lazyFree
      | none => false := by
  unfold Mem.isLazyFree Mem.vmMeta
  rcases m.cells a with _ | ⟨_ | ⟨p, v⟩, x⟩ <;> rfl

theorem isLazyFree_congr {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.isLazyFree a = m.isLazyFree a := by
  rw [isLazyFree_eq, isLazyFree_eq, h]

/-! ## `AvailNotLazy` under memory changes -/

/-- `AvailNotLazy` under a memory change that sets no byte lazily freed. -/
theorem availNotLazy_mono {s s' : State} {st : MallocngState} (hy : AvailNotLazy s st)
    (hm : ∀ a, s.mem.isLazyFree a = false → s'.mem.isLazyFree a = false) :
    AvailNotLazy s' st :=
  fun i hi => hm _ (hy i hi)

/-- `AvailNotLazy` under a memory change keeping `isLazyFree`. -/
theorem availNotLazy_mem {s s' : State} {st : MallocngState} (hy : AvailNotLazy s st)
    (hm : ∀ a, s'.mem.isLazyFree a = s.mem.isLazyFree a) : AvailNotLazy s' st :=
  availNotLazy_mono hy (fun a h => (hm a).trans h)

/-- `AvailNotLazy` under a memory change keeping VM metadata. -/
theorem availNotLazy_vm {s s' : State} {st : MallocngState} (hy : AvailNotLazy s st)
    (hv : ∀ a, s'.mem.vmMeta a = s.mem.vmMeta a) : AvailNotLazy s' st :=
  availNotLazy_mem hy (fun a => isLazyFree_congr (hv a))

/-- `AvailNotLazy` under a memory change keeping permissions and VM metadata. -/
theorem availNotLazy_pv {s s' : State} {st : MallocngState} (hy : AvailNotLazy s st)
    (hpv : ∀ a, s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a) :
    AvailNotLazy s' st :=
  availNotLazy_vm hy (fun a => (hpv a).2)

/-- `AvailNotLazy` under `HeapFrame` (same pure state). -/
theorem availNotLazy_frame {env : HeapEnv} {L : Live} {s s' : State} {st : MallocngState}
    (hy : AvailNotLazy s st) (hF : HeapFrame env L s s') : AvailNotLazy s' st :=
  availNotLazy_pv hy hF.1

/-! ## `AvailNotLazy` under pure-state changes -/

end Q812X4

end
end

section
section
/-! q812: `MInv_v4` under `HeapFrame` (`ChachaPolyCt.minv_frame_v4`): `Frame2`'s proof for the
`MInv_v2` conjuncts, with `MExtra3` and `AvailNotLazy` kept since permissions and VM metadata are. -/

open ChachaPolyCt Arm64 Mng

open Q812Fr2 in
theorem ChachaPolyCt.minv_frame_v4_dev :
    ∀ env L R b n t s s', MInv_v4 env L R b n t s → HeapFrame env L s s' →
      MInv_v4 env L R b n t s' := by
  intro env L R b n t s s' hI hF
  obtain ⟨st, rs, hsi, hext, hnet, hrep, hsep, habs, hlive, hstart, hacct, hl3, hl48, hx3, hy⟩ := hI
  have hx3' := Q812X3.mextra3_frame hx3 hF
  have hy' := Q812X4.availNotLazy_frame hy hF
  obtain ⟨hpv, hbytes, hbrk, hbrkS, hphys, _⟩ := hF
  have hp : PV s.mem s'.mem := hpv
  -- bytes of the allocator's regions, off the live blocks
  have hreg : ∀ a, InMRegion st rs a → ¬ InLive L a → s'.mem.read8 a = s.mem.read8 a := by
    intro a ha hl
    obtain ⟨_, _, ho, hi⟩ := hsep.1 a ha
    exact hbytes a hl ho (Or.inl hi)
  -- static bytes of the image
  have himg : ∀ a, InImage a → (HeapStatic a ∨ FrozenStatic a) → s'.mem.read8 a = s.mem.read8 a := by
    intro a ha hsf
    refine hbytes a ?_ (fun ho => env.others_offImage a ho ha) (Or.inr hsf)
    rintro ⟨e, he, hr⟩
    exact ((hlive.2 e he).2 a hr).2.2 ha
  have hlibc : ∀ x j, x + j < 0x68 → s'.mem.read8 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) =
      s.mem.read8 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) := fun x j h =>
    himg _ (libc_image (libc_in j x h)) (Or.inr (Or.inr (Or.inl (libc_in j x h))))
  have hmeta : ∀ a, InMetaArea st a → s'.mem.read8 a = s.mem.read8 a := fun a ha =>
    hreg a (Or.inr (Or.inl ha)) (meta_noLive hsi hsep habs ha)
  refine ⟨st, rs, hsi, hext, hnet, ?_, hsep, habs, ?_, ?_, ?_, ?_, ?_, hx3', hy'⟩
  · -- MRep
    obtain ⟨hctx, hmas, hfree, hgroups, hav, hb1, hb2⟩ := hrep
    refine ⟨ctxRep_tr hp (fun a ha => himg a (heapStatic_image ha) (Or.inl ha)) hctx,
      fun ma hma => metaAreaRep_tr hp hsi hmeta hma (hmas ma hma),
      fun i hi => freeMetaRep_tr hp hsi hmeta (List.getElem_mem hi) (hfree i hi),
      fun g hg => ?_, fun i hi => by rw [(hpv _).1]; exact hav i hi,
      by rw [hbrk]; exact hb1, by rw [hbrkS]; exact hb2⟩
    have hwf := si_wf hsi g hg
    have F := gfacts hwf
    refine groupRep_tr hp F (fun y hy hn => ?_) (fun y hy => ?_) (hgroups g hg)
    · obtain ⟨hnl, htop⟩ := frame_noLive hsi hsep habs hg hy hn
      exact hreg _ (Or.inl htop) hnl
    · obtain ⟨_, _, ⟨ma, hma, k, hk, hmeq⟩, _⟩ := hwf
      have hc := (si_metaAreas hsi ma hma).2.2.2.2
      unfold META_AREA_NSLOTS at hc
      rw [hmeq, add_ofNat_add]
      exact hmeta _ (inMeta_of hsi hma (by omega))
  · -- HeapLive
    refine ⟨hlive.1, fun e he => ⟨(hlive.2 e he).1, fun a ha => ?_⟩⟩
    obtain ⟨x, y, z⟩ := (hlive.2 e he).2 a ha
    exact ⟨isRw_tr hp x, y, z⟩
  · -- MStart
    intro h0
    obtain ⟨hL, henv, auxv, pairs, x1, x2, x3, x4, x5, x6, x7⟩ := hstart h0
    subst hL
    have x2' := x2
    simp only [List.length_append, List.length_cons, List.length_nil] at x2'
    have hne : ∀ i < pairs.length, readLe s.mem (auxv + BitVec.ofNat 64 (16 * i)) 8 ≠ 0 := by
      intro i hi; rw [(x3 i hi).1]; exact (x3 i hi).2.2
    have hsame : ∀ j < 16 * (pairs.length + 1), s'.mem.read8 (auxv + BitVec.ofNat 64 j) =
        s.mem.read8 (auxv + BitVec.ofNat 64 j) := by
      intro j hj
      have hin : InRange auxv (16 * (pairs.length + 1)) (auxv + BitVec.ofNat 64 j) := by
        unfold InRange; rw [toNat_add_ofNat _ _ (by omega)]; omega
      exact hbytes _ (fun ⟨e, he, _⟩ => by cases he)
        ((henv.1.2 auxv pairs.length 0 x1 hne).1 _ hin)
        (Or.inl ((henv.2 auxv pairs.length 0 x1 hne).1 _ hin))
    have hr : ∀ y, y + 8 ≤ 16 * (pairs.length + 1) →
        readLe s'.mem (auxv + BitVec.ofNat 64 y) 8 = readLe s.mem (auxv + BitVec.ofNat 64 y) 8 := by
      intro y hy
      apply readLe_congr
      intro j hj
      rw [add_ofNat_add]; exact hsame _ (by omega)
    have hl8 : readLe s'.mem (libcAddr + 8#64) 8 = readLe s.mem (libcAddr + 8#64) 8 :=
      readLe_congr 8 _ (fun j hj => hlibc 8 j (by omega))
    refine ⟨rfl, ⟨⟨fun a ha => by rw [(hpv a).1]; exact henv.1.1 a ha, ?_⟩, ?_⟩, auxv, pairs,
      by rw [hl8]; exact x1, x2, fun i hi => ?_, by rw [hr _ (by omega)]; exact x4,
      fun j hj => isReadable_tr hp (x5 j hj), x6,
      fun rnd hrnd => ⟨(x7 rnd hrnd).1, fun j hj => isReadable_tr hp ((x7 rnd hrnd).2 j hj)⟩⟩
    · exact auxv_clause_tr (fun auxv k => ∀ a, InRange auxv (16 * (k + 1)) a → ¬ env.others a)
        (fun rnd => ∀ a, InRange (BitVec.ofNat 64 rnd) 16 a → ¬ env.others a) auxv pairs.length
        hl8 x1 x4 hr henv.1.2
    · exact auxv_clause_tr (fun auxv k => ∀ a, InRange auxv (16 * (k + 1)) a → ¬ InImage a)
        (fun rnd => ∀ a, InRange (BitVec.ofNat 64 rnd) 16 a → ¬ InImage a) auxv pairs.length
        hl8 x1 x4 hr henv.2
    · rw [hr _ (by omega), hr _ (by omega)]; exact x3 i hi
  · -- MAcct
    obtain ⟨Bh, Nh, Th, I0, T0, ivs, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hacct
    refine ⟨Bh, Nh, Th, I0, T0, ivs, a1, a2, a3, by rw [hphys]; exact a4, a5, a6, fun a ha hs => ?_,
      a8, a9⟩
    rw [(hpv a).1] at hs; exact a7 a ha hs
  · -- `need_locks`
    have := hlibc 3 0 (by omega)
    simp only [BitVec.add_zero] at this
    rw [this]; exact hl3
  · -- `page_size`
    rw [readLe_congr 8 _ (fun j hj => hlibc 48 j (by omega))]; exact hl48

end
end

section
section


end
end

section
section
/-!
# q812 level 1 over `MInv_v4`: `malloc`, `free` and `realloc(NULL, n)` as tail calls

`Wrap2`'s proofs with `MInv_v4`: the callee contracts over `MInv_v4` come from the `_nested_v4`
contracts (stack need weakened, `ZeroFresh` dropped), the frame steps from `minv_frame_v4_dev`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812W4

open Q812W2

theorem pre_weaken {env : HeapEnv} {p : HeapArgs} {s : State} (h : HeapCallPre MInv_v4 env p s) :
    MInv_v4 env p.L p.R p.b p.n p.t s ∧
      (∀ a, p.sec.mem a → InLive p.L a ∨ env.others a) ∧ ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 30 ∧
      StackOk p.stackLo (heapStackNeed - 256) s ∧ ∀ a, stackBelow p.stackLo s.sp a → env.others a :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Q812Wk.stackOk_weaken h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- `__libc_malloc_impl` over `MInv_v4` (from `minv_mallocImplZOk_nested_v4`). -/
theorem mallocImplOk_v4 :
    ∀ k, KernelOk k → ∀ env,
      Arm64Ct.CtCall ImageLoaded EnvOk EnvKept
        (returnSites mallocAddr ++ returnSites reallocAddr ++ [0x100cf8c#64]) InMain
        (kernelProgram k) 0x100c75c#64
        (fun (p : HeapArgs) s => HeapCallPre MInv_v4 env p s ∧ s.regs.read 0 = BitVec.ofNat 64 p.req ∧
          1 ≤ p.req ∧ p.req ≤ p.R ∧ mallocPhysCost p.req ≤ p.b ∧
          mapCountCost p.req ≤ p.n ∧ mapByteCost p.req ≤ p.t)
        (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
        (fun p s₀ s => HeapCallPost env p.L p.stackLo (fun _ => False) (fun _ => False) s₀ s ∧
          let ptr := s.regs.read 0
          FreshBlock env.others p.L s.mem ptr p.req ∧
          MInv_v4 env (p.L ++ [(ptr, p.req)]) p.R (p.b - mallocPhysCost p.req)
            (p.n - mapCountCost p.req) (p.t - mapByteCost p.req) s) := by
  intro k hk env
  exact Q812Z.ctCall_post_mono
    (Q812Wk.ctCall_pre_mono (ChachaPolyCt.minv_mallocImplZOk_nested_v4 k hk env)
      (fun _ _ h => ⟨pre_weaken h.1, h.2⟩))
    (fun _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, Q812X4.z_to_v4 h3⟩)

theorem hcp_pc {env : HeapEnv} {p : HeapArgs} {s : State} (x : BitVec 64)
    (h : HeapCallPre MInv_v4 env p s) : HeapCallPre MInv_v4 env p { s with pc := x } :=
  ⟨ChachaPolyCt.minv_frame_v4_dev env p.L p.R p.b p.n p.t s _ h.1
    ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl⟩,
    h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩


theorem mallocOk (k : State → State) (hk : KernelOk k) :
    HeapMallocOk (kernelProgram k) MInv_v4 := by
  intro env
  have hc := Q812W4.mallocImplOk_v4 k hk env
  unfold Arm64Ct.CtCall at hc
  unfold ChachaPolyCt.CtCall Arm64Ct.CtCall
  refine Arm64Ct.ctCallOut_of_treach k (fun p s hpc hrun hil _ hpre hlow => ?_)
  have hra : ∀ b, ((s b).regs.read 30).toNat < 0x100b300 :=
    fun b => mallocSites_lt _ (hpre b).2.2.2.1
  have hg : Q772.Good s := fun b => ⟨Q772.code_of_loaded (hil b), hrun b, (hpre b).2.1⟩
  refine tst 0x100b31c#64 0xa31c (.b 0x1440#64) [] (fun _ u => { u with pc := 0x100c75c#64 })
    rfl hg hpc hra (fun _ => Nat.le_refl _) (fun b => ?_) (fun b => ?_) Q772.clean_nil ?_
  · simp only [execInstPure, hpc b, CpuState.setPC]; rfl
  · unfold instEffects; rw [(hpre b).2.1]; rfl
  refine tail hc p (fun _ => rfl) hrun (fun b => hil b)
    (fun b => ncs (pcv := 0x100c75c#64) (hrun b) rfl (hra b) (by decide)) (fun b => ?_) (lowEq_pc hlow _)
    (fun _ => rfl) (fun _ => rfl) ?_
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpre b
    exact ⟨h1, h2, h3, List.mem_append_left _ (List.mem_append_left _ h4),
      hcp_pc _ h5, h6⟩
  · intro w U hcs hilU hlowU hpost
    exact ⟨hcs, hilU false, hilU true, w, hlowU, hpost⟩

/-! ## `free` -/


end Q812W4

theorem ChachaPolyCt.minv_mallocOk_v4_dev :
    ∀ k, KernelOk k → HeapMallocOk (kernelProgram k) MInv_v4 := Q812W4.mallocOk

end
end

section
open ChachaPolyCt

open ChachaPolyCt

theorem solution :
    ∀ k, KernelOk k → HeapMallocOk (kernelProgram k) MInv_v4 := by
  apply ChachaPolyCt.minv_mallocOk_v4_dev <;> assumption

end
