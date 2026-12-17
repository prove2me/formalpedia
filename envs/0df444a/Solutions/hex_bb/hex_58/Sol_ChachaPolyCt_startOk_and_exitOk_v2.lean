-- Prove2me | solution 1 for ChachaPolyCt.startOk_and_exitOk_v2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T19:02:55.4269+00:00
-- url     : https://prove2.me/submissions/82169cbd-ffc0-4d46-9488-acf6147dec1b

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_6c.hex_4f.Def_ChachaPolyCt_Ossl
import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys
import Definitions.hex_9b.hex_fb.Def_ChachaPolyCt_Sys_v2
import Definitions.hex_b5.hex_43.Def_Q854S001
import Definitions.hex_cb.hex_8d.Def_Q854S002
import Definitions.hex_0c.hex_fb.Def_Q854S003
import Theorems.hex_90.hex_10.Thm_Arm64Ct_reaches_of_runTo_kernel
import Theorems.hex_05.hex_9e.Thm_Arm64Ct_runTo_det_kernel
import Theorems.hex_22.hex_9e.Thm_ChachaPolyCt_Inst_code_of_imageLoaded
import Theorems.hex_e6.hex_54.Thm_ChachaPolyCt_Inst_envKept_of_frame
import Theorems.hex_40.hex_3e.Thm_ChachaPolyCt_Inst_exitBytes_image
import Theorems.hex_15.hex_c3.Thm_ChachaPolyCt_Inst_frozenStatic_image
import Theorems.hex_16.hex_21.Thm_ChachaPolyCt_Inst_got_image
import Theorems.hex_64.hex_3f.Thm_Q770_exit_run_q854s
import Theorems.hex_3a.hex_a8.Thm_Q770_startup_q854s

section
-- module Solutions.Q854S.Q770.Common
/-!
# Shared lemmas for M3 and M5 (q770): determinism, runs, instruction fetch
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

theorem runTo_det (k : State → State) {stop : State → Prop} {s t u : State} {a b : List Effect}
    (h1 : RunTo (kernelProgram k) stop s t a) (h2 : RunTo (kernelProgram k) stop s u b) :
    t = u ∧ a = b :=
  Arm64Ct.runTo_det_kernel k h1 h2

theorem reaches_of_runTo (k : State → State) {stop : State → Prop} {s t : State} {a : List Effect}
    (h : RunTo (kernelProgram k) stop s t a) (tr : List Effect) :
    StepReachesTrace (kernelProgram k) (fun s _ => stop s) s tr :=
  Arm64Ct.reaches_of_runTo_kernel k h tr

/-- To prove a `CtRun` over `kernelProgram k` it is enough to exhibit, for the two entry states, one
run each, and prove the relational and functional clauses of those two runs. -/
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

theorem toNat_add_ofNat (x : BitVec 64) (i : Nat) (h : x.toNat + i < 2 ^ 64) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

theorem code_of_loaded {s : State} (h : ImageLoaded s) : Code s.mem :=
  ChachaPolyCt.Inst.code_of_imageLoaded h

end Q770
end

section
-- module Solutions.Q854S.Q770.Env
/-! # Fixed static regions are in the image (q785; cf. the repo's checks/EnvLayout.lean, no macros) -/

open ChachaPolyCt

namespace Q785

open Arm64

theorem exitBytes_img : ∀ a, ExitBytes a → InImage a :=
  fun _ h => ChachaPolyCt.Inst.exitBytes_image h
theorem frozen_img : ∀ a, FrozenStatic a → InImage a :=
  fun _ h => ChachaPolyCt.Inst.frozenStatic_image h

theorem got_img : ∀ a, InGot a → InImage a :=
  fun _ h => ChachaPolyCt.Inst.got_image h

/-- `EnvKept` from a run that kept every permission and VM metadata, the thread pointer, and
every byte outside `F`, where `F` holds no frozen byte. -/
theorem envKept_of {s₀ s : State} {F : BitVec 64 → Prop}
    (hp : ∀ a, s.mem.perm a = s₀.mem.perm a) (hv : ∀ a, s.mem.vmMeta a = s₀.mem.vmMeta a)
    (hb : ∀ a, ¬ F a → s.mem.read8 a = s₀.mem.read8 a) (htp : s.tpidrEl0 = s₀.tpidrEl0)
    (hF : ∀ a, F a → ¬ FrozenStatic a) : EnvKept s₀ s :=
  ChachaPolyCt.Inst.envKept_of_frame hp hv hb htp hF

end Q785
end

section
-- module Solutions.Q854S.Q770.SysStep
/-!
# Symbolic execution lemmas for the system-call and exit paths (q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Memory -/

theorem metaReadable_eq (m m' : Memory) (a : BitVec 64) (h : m'.vmMeta a = m.vmMeta a) :
    m'.metaReadable a = m.metaReadable a := by
  unfold Mem.vmMeta at h
  unfold Mem.metaReadable
  revert h
  rcases m'.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;>
  rcases m.cells a with _ | ⟨_ | ⟨p2, v2⟩, b2⟩ <;> intro h <;>
  first
    | rfl
    | (cases h; rfl)
    | exact absurd h (by simp)

theorem Inv.refl (F : BitVec 64 → Prop) (m : Memory) : Inv F m m :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem add_one_ofNat (a : BitVec 64) (j : Nat) :
    a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_comm (1#64)]

theorem allPerm_of (m : Memory) (p : Option Perm → Bool) (a : BitVec 64) (n : Nat)
    (h : ∀ i, i < n → p (m.perm (a + BitVec.ofNat 64 i)) = true) : m.allPerm p a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold Mem.allPerm
    have h0 := h 0 (by omega)
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _] at h0
    rw [h0, ih (a + 1#64) (fun i hi => by rw [add_one_ofNat]; exact h (i + 1) (by omega))]
    rfl

theorem allMeta_of (m : Memory) (a : BitVec 64) (n : Nat)
    (h : ∀ i, i < n → m.metaReadable (a + BitVec.ofNat 64 i) = true) :
    m.allMetaReadable a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold Mem.allMetaReadable
    have h0 := h 0 (by omega)
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _] at h0
    rw [h0, ih (a + 1#64) (fun i hi => by rw [add_one_ofNat]; exact h (i + 1) (by omega))]
    rfl

theorem Inv.canRead {F : BitVec 64 → Prop} {m₀ m : Memory} (h : Inv F m₀ m) (a : BitVec 64)
    (n : Nat) (ha : ∀ i, i < n → IsReadable m₀ (a + BitVec.ofNat 64 i)) : m.canRead a n = true := by
  unfold Mem.canRead
  rw [allPerm_of _ _ _ _ (fun i hi => ?_), allMeta_of _ _ _ (fun i hi => ?_)]
  · rfl
  · rw [metaReadable_eq m₀ m _ (h.2.1 _)]; exact (ha i hi).2
  · obtain ⟨⟨p, hp, hr⟩, _⟩ := ha i hi
    rw [h.1, hp]; exact hr

theorem IsRw.readable {m : Memory} {a : BitVec 64} (h : IsRw m a) : IsReadable m a :=
  ⟨⟨Perm.rw, h.1, rfl⟩, h.2⟩

theorem Inv.image {F : BitVec 64 → Prop} {m₀ : Memory} {s s' : State} (h : Inv F m₀ s'.mem)
    (hF : ∀ a, F a → IsRw m₀ a) (hG : ∀ a, F a → ¬ InGot a) (hs : s.mem = m₀)
    (hI : ImageLoaded s) : ImageLoaded s' := by
  subst hs
  refine ⟨fun r hr hfr i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨p, mr, rd⟩ := hI.1 r hr hfr i hi
    refine ⟨by rw [h.1]; exact p, by rw [metaReadable_eq s.mem _ _ (h.2.1 _)]; exact mr, ?_⟩
    rw [h.2.2 _ (fun f => ?_)]
    · exact rd
    · have := (hF _ f).1
      rw [p] at this
      rw [Option.some.inj this] at hfr
      exact absurd hfr (by decide)
  · obtain ⟨p, mr, rd⟩ := hI.2 i hi
    refine ⟨by rw [h.1]; exact p, by rw [metaReadable_eq s.mem _ _ (h.2.1 _)]; exact mr, ?_⟩
    rw [h.2.2 _ (fun f => hG _ f ?_)]
    · exact rd
    · have hg : gotLen = 0x68 := rfl
      have hga : gotAddr.toNat = 0x100fe10 := rfl
      unfold InGot
      rw [toNat_add_ofNat _ _ (by omega)]
      omega

/-! ## 64-bit loads after stores -/

/-! ## States -/

theorem self_mk (e : State) : e = mk e e.regs.regs e.sp e.pc e.pstate e.mem := rfl

variable (k : State → State) (e : State)

/-- A nested run that ends at the call's return is the call's run. -/
theorem Run.call {s v : State} {tr : List Effect} (h : Run k e s v tr) (hv : CallStop e v) :
    RunTo (kernelProgram k) (CallStop e) s v tr := by
  induction h with
  | here _ => exact .here hv
  | step hc hs _ ih => exact .step (fun h => hc (Or.inl h)) hs (ih hv)

/-- A nested run from the entry state to the call's return gives `StaysNested`. -/
theorem Run.nested {v : State} {tr : List Effect} (h : Run k e e v tr) (hv : CallStop e v) :
    StaysNested (kernelProgram k) e := by
  intro v' tr' h'
  obtain ⟨rfl, rfl⟩ := runTo_det k (Run.call k e h hv) h'
  exact h

/-! ## Instruction forms -/

end Q770
end

section
-- module Solutions.Q854S.Q770.ExitOk
/-!
# M5: `exit` on the driver binary (q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Q770

/-! ## More instruction forms -/

/-! ## Flags, extensions and little-endian reads -/

theorem sites_exit : ∀ x ∈ returnSites exitAddr, x.toNat < 0x100b000 := by
  intro x hx
  have h : (returnSites exitAddr).all (fun x => Nat.ble (x.toNat + 1) 0x100b000) = true := by
    decide +kernel
  exact Nat.le_of_ble_eq_true (List.all_eq_true.1 h x hx)

/-! ## The path -/

/-! ## The contract -/

/-- The two final states of `exit` agree off the secrets. -/
theorem exit_low (S : Secrets) (lo : BitVec 64) (s1 s2 : State) (low : LowEq S s1 s2)
    (p0 : ¬ S.regs 0) (v pc c1' c2' : BitVec 64) (rf1 rf2 : BitVec 5 → BitVec 64)
    (ps1 ps2 : PState) (m1 m2 : Memory) (link : BitVec 64)
    (I1 : Inv (stackBelow lo s1.sp) s1.mem m1) (I2 : Inv (stackBelow lo s2.sp) s2.mem m2)
    (a1 : rf1 19 = ((s1.regs.read 0).setWidth 32).setWidth 64)
    (a2 : rf2 19 = ((s2.regs.read 0).setWidth 32).setWidth 64)
    (b1 : rf1 29 = s1.sp + v) (b2 : rf2 29 = s2.sp + v)
    (c1 : rf1 30 = link) (c2 : rf2 30 = link)
    (O1 : ∀ i : BitVec 5, 19 ≤ i.toNat → i ≠ 19 → i ≠ 29 → i ≠ 30 → rf1 i = s1.regs.read i)
    (O2 : ∀ i : BitVec 5, 19 ≤ i.toNat → i ≠ 19 → i ≠ 29 → i ≠ 30 → rf2 i = s2.regs.read i)
    (hc : c1' = c2') (sp12 : s2.sp = s1.sp) (r0eq : s2.regs.read 0 = s1.regs.read 0) :
    LowEq (Secrets.afterCall S (fun _ => False) (stackBelow lo s1.sp))
      ((mk s1 rf1 (s1.sp + v) pc ps1 m1).setStatus (.Exited c1'))
      ((mk s2 rf2 (s2.sp + v) pc ps2 m2).setStatus (.Exited c2')) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun h => absurd trivial h,
    fun a => ?_, fun a => ?_, fun a ha => ?_, ?_, rfl, low.2.2.2.2.2.2.2.2.2.1,
    low.2.2.2.2.2.2.2.2.2.2.1, low.2.2.2.2.2.2.2.2.2.2.2.1, low.2.2.2.2.2.2.2.2.2.2.2.2.1,
    ?_, low.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · have hi19 : 19 ≤ i.toNat := by
      have : ¬ (i.toNat ≤ 18) := fun h => hi (Or.inr ⟨h, not_false⟩)
      omega
    show rf1 i = rf2 i
    by_cases h19 : i = 19
    · subst h19; rw [a1, a2, r0eq]
    by_cases h29 : i = 29
    · subst h29; rw [b1, b2, sp12]
    by_cases h30 : i = 30
    · subst h30; rw [c1, c2]
    rw [O1 i hi19 h19 h29 h30, O2 i hi19 h19 h29 h30]
    exact low.1 i (fun h => hi (Or.inl h))
  · exact low.2.1 i (fun h => hi (Or.inl h))
  · exact absurd trivial hi
  · show m1.perm a = m2.perm a
    rw [I1.1, I2.1]; exact low.2.2.2.2.1 a
  · show m1.vmMeta a = m2.vmMeta a
    rw [I1.2.1, I2.2.1]; exact low.2.2.2.2.2.1 a
  · show m1.read8 a = m2.read8 a
    have n1 : ¬ stackBelow lo s1.sp a := fun h => ha (Or.inr h)
    rw [I1.2.2 a n1, I2.2.2 a (by rw [sp12]; exact n1)]
    exact low.2.2.2.2.2.2.1 a (fun h => ha (Or.inl h))
  · show s1.sp + _ = s2.sp + _
    rw [sp12]
  · show ExecStatus.Exited _ = ExecStatus.Exited _
    rw [hc]

theorem exitOk (k : State → State) (hk : KernelOk k) : ExitOk (kernelProgram k) := by
  refine ⟨ctRun_of_runs k ?_, ?nest⟩
  intro p s1 s2 hpc1 hrun1 img1 img2 _ _ pre1 pre2 low
  obtain ⟨-, dit1, al1, ret1, view1, _, p0, room1, -, st1⟩ := pre1
  obtain ⟨-, dit2, al2, ret2, view2, _, _, room2, -, st2⟩ := pre2
  have hpc2 : s2.pc = exitAddr := by
    rw [← low.2.2.2.2.2.2.2.2.1]; exact hpc1
  have hrun2 : s2.status = .Running := by
    rw [← low.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hrun1
  have sp12 : s2.sp = s1.sp := (low.2.2.2.2.2.2.2.1).symm
  have r0eq : s2.regs.read 0 = s1.regs.read 0 := (low.1 0 p0).symm
  have eroom : exitStackNeed = 1024 := rfl
  obtain ⟨t1, rf1, ps1, m1, R1, E1, O1, a1, b1, c1, I1⟩ :=
    exit_run_q854s k hk s1 p.stackLo ⟨hrun1, dit1, sites_exit _ ret1⟩ hpc1 (code_of_loaded img1) al1
      (by omega) view1 (fun a h => ⟨(st1 a h).1, fun g => (st1 a h).2 (Q785.exitBytes_img a g)⟩) _ rfl
  obtain ⟨t2, rf2, ps2, m2, R2, E2, O2, a2, b2, c2, I2⟩ :=
    exit_run_q854s k hk s2 p.stackLo ⟨hrun2, dit2, sites_exit _ ret2⟩ hpc2 (code_of_loaded img2) al2
      (by omega) view2 (fun a h => ⟨(st2 a h).1, fun g => (st2 a h).2 (Q785.exitBytes_img a g)⟩) _ rfl
  have rw1 : ∀ a, stackBelow p.stackLo s1.sp a → IsRw s1.mem a := fun a h => (st1 a h).1
  have rw2 : ∀ a, stackBelow p.stackLo s2.sp a → IsRw s2.mem a := fun a h => (st2 a h).1
  have g1 : ∀ a, stackBelow p.stackLo s1.sp a → ¬ InGot a := fun a h g => (st1 a h).2 (Q785.got_img a g)
  have g2 : ∀ a, stackBelow p.stackLo s2.sp a → ¬ InGot a := fun a h g => (st2 a h).2 (Q785.got_img a g)
  have m1e : t1.mem = m1 := by rw [E1]; rfl
  have m2e : t2.mem = m2 := by rw [E2]; rfl
  have img1' : ImageLoaded t1 := Inv.image (F := stackBelow p.stackLo s1.sp) (m₀ := s1.mem)
    (s := s1) (s' := t1) (by rw [m1e]; exact I1) rw1 g1 rfl img1
  have img2' : ImageLoaded t2 := Inv.image (F := stackBelow p.stackLo s2.sp) (m₀ := s2.mem)
    (s := s2) (s' := t2) (by rw [m2e]; exact I2) rw2 g2 rfl img2
  refine ⟨t1, t2, _, _, Run.call k _ R1 (by rw [E1]; exact Or.inr (Or.inl ⟨_, rfl⟩)),
    Run.call k _ R2 (by rw [E2]; exact Or.inr (Or.inl ⟨_, rfl⟩)), ?_, img1', img2', (), ?_, ?_, ?_⟩
  · rw [sp12, r0eq]
    unfold exitTrace ctTraceEquiv
    exact ⟨_, rfl, rfl⟩
  · generalize (0xffffffffffffffe0#64 : BitVec 64) = v at E1 E2 b1 b2
    rw [E1, E2]
    exact exit_low p.sec p.stackLo s1 s2 low p0 v _ _ _ rf1 rf2 ps1 ps2 m1 m2 _ I1 I2 a1 a2 b1 b2 c1 c2 O1 O2
      (by rw [r0eq]) sp12 r0eq
  · refine ⟨Q785.envKept_of (F := stackBelow p.stackLo s1.sp) (by rw [m1e]; exact I1.1)
      (by rw [m1e]; exact I1.2.1) (by rw [m1e]; exact I1.2.2) (by rw [E1]; rfl)
      (fun a h g => (st1 a h).2 (Q785.frozen_img a g)), by rw [E1]; rfl, by rw [E1]; rfl⟩
  · refine ⟨Q785.envKept_of (F := stackBelow p.stackLo s2.sp) (by rw [m2e]; exact I2.1)
      (by rw [m2e]; exact I2.2.1) (by rw [m2e]; exact I2.2.2) (by rw [E2]; rfl)
      (fun a h g => (st2 a h).2 (Q785.frozen_img a g)), by rw [E2]; rfl, by rw [E2]; rfl⟩

  case nest =>
    intro p s hpc hrun img _ pre
    obtain ⟨-, dit1, al1, ret1, view1, _, p0, room1, -, st1⟩ := pre
    have eroom : exitStackNeed = 1024 := rfl
    obtain ⟨t1, rf1, ps1, m1, R1, E1, -⟩ :=
      exit_run_q854s k hk s p.stackLo ⟨hrun, dit1, sites_exit _ ret1⟩ hpc (code_of_loaded img) al1
        (by omega) view1 (fun a h => ⟨(st1 a h).1, fun g => (st1 a h).2 (Q785.exitBytes_img a g)⟩) _ rfl
    exact Run.nested k s R1 (by rw [E1]; exact Or.inr (Or.inl ⟨_, rfl⟩))
end Q770
end

section
-- module Solutions.Q854S.Q770.StartBase
/-!
# Framework for `StartOk_v2` (q770)

`StartOk_v2` is relational, but the two start states differ only in the contents of standard input,
which startup never touches. Here:

* `Runs k s t`: a run from `s` to `t` that is the same for every operating-system state
  `o` (so for every standard input), with a fixed trace free of `.varTime`;
* `Runs.step`, `Runs.setTid`: single instruction steps (the latter the only system call of startup);
* `startOk_of_single`: `StartOk_v2` follows from `SingleStart`, a statement about ONE run.
-/

open Arm64 Arm64.Process ChachaPolyCt

namespace Q770

theorem stop_setOs (o : LinuxOsState) (s : St) : Stop (setOs o s) ↔ Stop s := Iff.rfl

end Q770
end

section
-- module Solutions.Q854S.Q770.StartRel
/-!
# `StartOk_v2` reduces to a statement about one run (q770)
-/

open Arm64 Arm64.Process ChachaPolyCt

namespace Q770

/-- The loader uses standard input only to fill `fs.stdin`. -/
theorem loadState_stdin (img : ElfImage) (i : ProcessInputs) (x : Bytes) :
    img.loadState { i with stdin := x } =
      (img.loadState i).map (fun s => setOs (setStdin x s.os) s) := by
  have e : buildInitialStack img { i with stdin := x } = buildInitialStack img i := rfl
  unfold ElfImage.loadState
  simp only [e]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  cases buildInitialStack img i with
  | error m => rfl
  | ok r => rfl

theorem ctTraceEquiv_self {tr : List Effect} (h : NoVar tr) : ctTraceEquiv tr tr := by
  have : ∃ e, ctTrace? tr = some e := by
    unfold ctTrace?
    induction tr with
    | nil => exact ⟨[], rfl⟩
    | cons a l ih =>
      obtain ⟨e, he⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have ha : ∃ b, ctEffect? a = some b := by
        have := h a List.mem_cons_self
        unfold ctEffect?
        split
        · exact absurd rfl this
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      obtain ⟨b, hb⟩ := ha
      exact ⟨b :: e, by rw [List.mapM_cons, hb, he]; rfl⟩
  obtain ⟨e, he⟩ := this
  exact ⟨e, he, he⟩

theorem startOk_of_single (k : St → St) (H : SingleStart k) : StartOk_v2 (kernelProgram k) := by
  refine ctRun_of_runs k ?_
  intro p s₁ s₂ _ _ _ _ _ _ h1 h2 _
  obtain ⟨i₁, p1, c1, l1⟩ := h1
  obtain ⟨i₂, p2, c2, l2⟩ := h2
  -- the two inputs differ only in standard input
  have hpub : ctPub i₂ = ctPub i₁ := p2.trans p1.symm
  have ei : i₂ = { i₁ with stdin := i₂.stdin } := by
    have a := congrArg CtPub.argv hpub
    have b := congrArg CtPub.envp hpub
    have c := congrArg CtPub.execfn hpub
    have d := congrArg CtPub.files hpub
    have e := congrArg CtPub.dirs hpub
    have f := congrArg CtPub.init hpub
    obtain ⟨_, _, _, _, _, _, _⟩ := i₁
    obtain ⟨_, _, _, _, _, _, _⟩ := i₂
    simp only [ctPub] at a b c d e f
    subst a b c d e f
    rfl
  have hlen : i₂.stdin.length = i₁.stdin.length := congrArg CtPub.stdinLen hpub
  have es : s₂ = setOs (setStdin i₂.stdin s₁.os) s₁ := by
    have := loadState_stdin scriptImg i₁ i₂.stdin
    rw [← ei, l1, l2] at this
    exact Except.ok.inj this
  have hstd : s₁.os.fs.stdin = i₁.stdin := by
    have := loadState_stdin scriptImg i₁ i₁.stdin
    have e0 : ({ i₁ with stdin := i₁.stdin } : ProcessInputs) = i₁ := rfl
    rw [e0, l1] at this
    exact congrArg (fun s : St => s.os.fs.stdin) (Except.ok.inj this)
  obtain ⟨t₁, r1, o1, st1, im1, me1⟩ := H i₁ s₁ c1 l1
  obtain ⟨t₂, r2, o2, st2, im2, me2⟩ := H i₂ s₂ c2 l2
  have run : ∀ {s t : St}, Runs k s t → t.os = s.os → Stop t →
      ∃ a, NoVar a ∧ RunTo (kernelProgram k) Stop s t a ∧
        ∀ o, RunTo (kernelProgram k) Stop (setOs o s) (setOs o t) a := by
    intro s t r ho hs
    obtain ⟨a, na, ha⟩ := r
    have h : ∀ o, RunTo (kernelProgram k) Stop (setOs o s) (setOs o t) a := by
      intro o
      have := ha o _ [] (.here ((stop_setOs o t).2 hs))
      rwa [List.append_nil] at this
    refine ⟨a, na, ?_, h⟩
    have e1 : setOs s.os s = s := rfl
    have e2 : setOs s.os t = t := by rw [← ho]; rfl
    have := h s.os
    rwa [e1, e2] at this
  obtain ⟨a₁, n1, q1, g1⟩ := run r1 o1 st1
  obtain ⟨a₂, _, q2, _⟩ := run r2 o2 st2
  have q2' := g1 (setStdin i₂.stdin s₁.os)
  rw [← es] at q2'
  obtain ⟨et, ea⟩ := runTo_det k q2 q2'
  have stopEq : ∀ s : St, MainStop s = Stop := fun _ => rfl
  refine ⟨t₁, t₂, a₁, a₂, q1, q2, ?_, im1, im2, (), ?_, p1 ▸ me1, p2 ▸ me2⟩
  · rw [ea]; exact ctTraceEquiv_self n1
  · subst et
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    rw [o1]
    have e2 : (setOs (setStdin i₂.stdin s₁.os) t₁).os = setStdin i₂.stdin s₁.os := rfl
    rw [e2]
    refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    show s₁.os.fs.stdin.length = i₂.stdin.length
    rw [hstd, hlen]

end Q770
end

section
-- module Solutions.Q854S.Q770.Start1
/-!
# Startup (q770): symbolic-execution framework

`sx`: one instruction of a `Runs`; `ex_*`: the effect of each instruction form on `mk`.
`A n` is the address `n`.
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Instructions that commute with the operating-system state and are not variable-time -/

/-! ## Addresses -/

theorem A_toNat (n : Nat) (h : n < 2 ^ 64) : (A n).toNat = n := by
  unfold A; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem A_add (a k : Nat) (h : k < 2 ^ 63) : A a + BitVec.ofNat 64 k = A (a + k) := by
  unfold A; rw [BitVec.ofNat_add]

/-! ## The program counter -/

/-! ## One step -/

/-! ## Instruction forms -/

/-! ## Flags of a comparison -/

end Q770
end

section
-- module Solutions.Q854S.Q770.Start2
/-!
# Startup (q770): memory

`Base B T m0`: what startup needs of the loaded memory `m0` (stack `[B, T)`, startup frames in
`[B, B+4096)`). `OK B m0 m`: `m` differs from `m0` only in the startup footprint.
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

variable {B T : Nat} {m0 m : Memory}

theorem OK.refl (B : Nat) (m : Memory) : OK B m m := Inv.refl _ _

theorem Base.footRw (h : Base B T m0) : ∀ a, F B a → IsRw m0 a := by
  intro a ha
  have e : a = A a.toNat := by unfold A; simp
  rw [e]
  refine h.rw _ ?_
  have := h.fr
  unfold F Foot at ha
  omega

theorem OK.canRead (hb : Base B T m0) (h : OK B m0 m) (a n : Nat)
    (hr : (0x1000000 ≤ a ∧ a + n ≤ 0x1001000) ∨ (0x100f000 ≤ a ∧ a + n ≤ 0x1012000) ∨
      (B ≤ a ∧ a + n ≤ T)) : m.canRead (A a) n = true := by
  refine Inv.canRead h (A a) n (fun i hi => ?_)
  rw [show A a + BitVec.ofNat 64 i = A (a + i) from by unfold A; rw [BitVec.ofNat_add]]
  by_cases hc : 0x1000000 ≤ a + i ∧ a + i < 0x1001000
  · exact (hb.ro _ hc.1 hc.2).1
  · refine IsRw.readable (hb.rw _ ?_)
    have := hb.lo
    omega

/-! ## Reads after writes -/

/-! The forms the simplifier uses. -/

/-! ## Reads of the loaded memory preserved by `OK` -/

end Q770
end

section
-- module Solutions.Q854S.Q770.Start3
/-!
# Startup (q770): the loaded state
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Strings on the initial stack -/

theorem length_strBytes (l : List (List (BitVec 8))) : (strBytes l).length = strLen l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [strBytes, strLen, List.flatMap_cons, List.length_append, List.map_cons,
      List.sum_cons, List.length_singleton] at ih ⊢
    omega

theorem getElem_strAddrs (b : Nat) (l : List (List (BitVec 8))) (j : Nat) (hj : j < l.length) :
    (strAddrs b l)[j]'(by rw [length_strAddrs]; exact hj) = strAddr b l j := by
  induction l generalizing b j with
  | nil => simp at hj
  | cons s l ih =>
    cases j with
    | zero => simp [strAddrs, strAddr, strLen]
    | succ j =>
      simp only [strAddrs, List.getElem_cons_succ]
      rw [ih _ _ (by simpa using hj)]
      simp only [strAddr, strLen, List.take_succ_cons, List.map_cons, List.sum_cons]
      omega

theorem packC_eq (base : BitVec 64) (l : List (List (BitVec 8))) (off : Nat)
    (bs : List (BitVec 8)) (as : List (BitVec 64)) :
    l.foldl (fun (x : Nat × List (BitVec 8) × List (BitVec 64)) s =>
      let entry := s ++ [0#8]
      let addr := base + BitVec.ofNat 64 x.1
      (x.1 + entry.length, x.2.1 ++ entry, x.2.2 ++ [addr])) (off, bs, as)
    = (off + strLen l, bs ++ strBytes l,
        as ++ (strAddrs off l).map fun n => base + BitVec.ofNat 64 n) := by
  induction l generalizing off bs as with
  | nil => simp [strLen, strBytes, strAddrs]
  | cons s l ih =>
    rw [List.foldl_cons]
    simp only []
    rw [ih]
    simp [strLen, strBytes, strAddrs, Nat.add_assoc]

theorem packC (base : BitVec 64) (l : List (List (BitVec 8))) :
    packCStringList base l
      = (strLen l, strBytes l, (strAddrs 0 l).map fun n => base + BitVec.ofNat 64 n) := by
  unfold packCStringList
  have := packC_eq base l 0 [] []
  simp only [Nat.zero_add, List.nil_append] at this
  exact this

theorem strAddrs_shift (b : Nat) (l : List (List (BitVec 8))) :
    (strAddrs 0 l).map (fun n => b + n) = strAddrs b l := by
  have : ∀ c, (strAddrs c l).map (fun n => b + n) = strAddrs (b + c) l := by
    induction l with
    | nil => intro; rfl
    | cons s l ih => intro c; simp [strAddrs, ih, Nat.add_assoc]
  simpa using this 0

theorem foldl_len (l : List (List (BitVec 8))) (n : Nat) :
    l.foldl (fun n s => n + s.length + 1) n = n + strLen l := by
  induction l generalizing n with
  | nil => rfl
  | cons s l ih =>
    rw [List.foldl_cons, ih]
    simp [strLen]
    omega

/-! ## The layout -/

variable (i : ProcessInputs)

theorem add_A (n k : Nat) : A n + BitVec.ofNat 64 k = A (n + k) := by
  unfold A; rw [BitVec.ofNat_add]

theorem ofNat_toNat (x : BitVec 64) : A x.toNat = x := by unfold A; simp

theorem packC_A (b : Nat) (l : List (List (BitVec 8))) :
    packCStringList (A b) l = (strLen l, strBytes l, (strAddrs b l).map A) := by
  rw [packC]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  rw [← strAddrs_shift b l, List.map_map]
  exact List.map_congr_left (fun n _ => add_A b n)

theorem table_words : ([BitVec.ofNat 64 i.argv.length] ++ (strAddrs (argvB i) i.argv).map A ++ [0#64]
      ++ (strAddrs (envpB i) i.envp).map A ++ [0#64]) = (headW i).map A := by
  simp [headW, A]

theorem aux_words (h1 : platA i < 2 ^ 64) (h2 : infoB i < 2 ^ 64) (h3 : execA i < 2 ^ 64) :
    (([ (AuxvTag.phdr, scriptImg.phdrVaddr), (AuxvTag.phent, BitVec.ofNat 64 scriptImg.phent),
        (AuxvTag.phnum, BitVec.ofNat 64 scriptImg.phnum), (AuxvTag.pagesz, BitVec.ofNat 64 Obj.pageSize),
        (AuxvTag.base, 0#64), (AuxvTag.flags, 0#64), (AuxvTag.entry, scriptImg.entry),
        (AuxvTag.uid, i.init.auxv.uid), (AuxvTag.euid, i.init.auxv.euid),
        (AuxvTag.gid, i.init.auxv.gid), (AuxvTag.egid, i.init.auxv.egid),
        (AuxvTag.platform, A (platA i)), (AuxvTag.hwcap, i.init.auxv.hwcap), (AuxvTag.clktck, 100#64),
        (AuxvTag.secure, i.init.auxv.secure), (AuxvTag.random, A (infoB i)),
        (AuxvTag.hwcap2, i.init.auxv.hwcap2), (AuxvTag.execfn, A (execA i)) ] ++
      i.init.auxv.extra ++ [ (AuxvTag.null, 0#64) ]).flatMap fun x => [x.1, x.2])
      = (auxW i).map A := by
  have h : ∀ l : List (BitVec 64 × BitVec 64), (l.flatMap fun x => [x.1, x.2])
      = ((l.map fun p => (p.1.toNat, p.2.toNat)).flatMap fun p => [p.1, p.2]).map A := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih =>
      simp only [List.flatMap_cons, List.map_cons, List.map_append, List.map_nil, ih, ofNat_toNat]
  rw [h]
  unfold auxW
  congr 2
  rw [List.map_append, List.map_append]
  unfold auxPairs
  congr 1
  congr 1
  simp only [List.map_cons, List.map_nil, A_toNat _ h1, A_toNat _ h2, A_toNat _ h3]
  rfl

/-! ## What `ctPre` gives -/

theorem strLen_append (a b : List (List (BitVec 8))) : strLen (a ++ b) = strLen a + strLen b := by
  simp [strLen]

theorem sum9 (l : List (List (BitVec 8))) : (l.map fun a => a.length + 9).sum = strLen l + 8 * l.length := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [strLen, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem length_auxW (i : ProcessInputs) : (auxW i).length = 2 * (19 + i.init.auxv.extra.length) := by
  have h : ∀ l : List (Nat × Nat), (l.flatMap fun p => [p.1, p.2]).length = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, ih]; omega
  unfold auxW
  rw [h]
  simp [auxPairs]
  omega

theorem length_headW (i : ProcessInputs) : (headW i).length = i.argv.length + i.envp.length + 3 := by
  simp [headW, length_strAddrs]
  omega

theorem length_words (i : ProcessInputs) :
    (words i).length = (rawW i).length + (rawW i).length % 2 := by
  unfold words
  split
  · rename_i h
    simp only [beq_iff_eq] at h
    omega
  · rename_i h
    simp only [beq_iff_eq] at h
    rw [List.length_append, List.length_singleton]
    omega

theorem bnds (i : ProcessInputs) (h : ctPre i) : Bnds i := by
  obtain ⟨⟨hargs, ⟨haux, hstk⟩, _⟩, _, _, _, _, hs⟩ := h
  have htop : top i % 4096 = 0 ∧ top i ≤ 2 ^ 48 := hstk.top_aligned
  have hsz : i.init.stackSize % 4096 = 0 ∧ i.init.stackSize ≤ top i := hstk.size_aligned
  have hfl : 8 * 1024 * 1024 ≤ i.init.stackSize := hstk.size_floor
  have hce : i.init.stackSize ≤ 128 * 1024 * 1024 := hstk.size_ceil
  have hbf : 2 ^ 38 ≤ top i - i.init.stackSize := hstk.base_floor
  have hex : i.init.auxv.extra.length ≤ 6 := haux.extra_le
  unfold stackImageBound driverStackNeed at hs
  rw [sum9, strLen_append, List.length_append] at hs
  have hU : alignUp16 (upperRaw i) % 16 = 0 ∧ upperRaw i ≤ alignUp16 (upperRaw i) ∧
      alignUp16 (upperRaw i) ≤ upperRaw i + 15 := by
    unfold alignUp16; omega
  have hu : upperRaw i = 8 + strLen i.argv + strLen i.envp + (i.execfn.length + 1) + 8 := rfl
  have hw := length_words i
  have hr : (rawW i).length = i.argv.length + i.envp.length + 3 + 2 * (19 + i.init.auxv.extra.length) := by
    unfold rawW
    rw [List.length_append, length_headW, length_auxW]
  have hib : infoB i = top i - (16 + alignUp16 (upperRaw i)) := rfl
  have hsp : sp0 i = infoB i - 8 * (words i).length := rfl
  have hbot : botS i = top i - i.init.stackSize := rfl
  refine ⟨htop.2, by omega, by omega, hsz.2, by omega, by omega, by omega, by omega, haux.random16⟩

theorem length_tableB (i : ProcessInputs) : (tableB i).length = 8 * (words i).length := by
  unfold tableB
  generalize words i = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp [Obj.bytesLE]
    omega

theorem length_infoBytes (i : ProcessInputs) (h : Bnds i) :
    (infoBytesL i).length = 16 + alignUp16 (upperRaw i) := by
  have hu : upperRaw i = 8 + strLen i.argv + strLen i.envp + (i.execfn.length + 1) + 8 := rfl
  have : upperRaw i ≤ alignUp16 (upperRaw i) := by unfold alignUp16; omega
  unfold infoBytesL
  simp only [List.length_append, List.length_replicate, length_strBytes, h.rnd,
    List.length_cons, List.length_nil]
  omega

theorem length_stackBytes (i : ProcessInputs) (h : Bnds i) :
    (stackBytes i).length = top i - sp0 i := by
  have h1 := h.info
  have h2 := h.le
  have h3 : sp0 i = infoB i - 8 * (words i).length := rfl
  unfold stackBytes
  rw [List.length_append, length_tableB, length_infoBytes i h]
  have hw := length_words i
  have h4 := h.low
  omega

/-! ## `loadState` -/

theorem build_eq (i : ProcessInputs) (hp : ctPre i) :
    buildInitialStack scriptImg i = .ok (A (sp0 i), stackReg i) := by
  have hb := bnds i hp
  have h1 := hb.info
  have h2 := hb.le
  have h3 := hb.topLe
  have h4 := hb.size
  have h5 := hb.sizeLe
  have h6 := hb.botGe
  have h7 := hb.low
  have hU : upperRaw i ≤ alignUp16 (upperRaw i) := by unfold alignUp16; omega
  have hpl : platA i < 2 ^ 64 := by unfold platA; omega
  have hib : infoB i < 2 ^ 64 := by omega
  have hex : execA i < 2 ^ 64 := by
    have : upperRaw i = 8 + strLen i.argv + strLen i.envp + (i.execfn.length + 1) + 8 := rfl
    unfold execA envpB argvB platA; omega
  obtain ⟨⟨hargs, ⟨haux, hstk⟩, _⟩, _⟩ := hp
  have htop : top i % 4096 = 0 ∧ top i ≤ 2 ^ 48 := hstk.top_aligned
  have hsz : i.init.stackSize % 4096 = 0 ∧ i.init.stackSize ≤ top i := hstk.size_aligned
  have hfl : 8 * 1024 * 1024 ≤ i.init.stackSize := hstk.size_floor
  have c1 : (i.init.auxv.randomBytes.length != 16) = false := by rw [hb.rnd]; rfl
  have nz : ∀ l : List (BitVec 8), 0#8 ∉ l → l.contains 0#8 = false := by
    intro l h
    simpa using h
  have c2 : (i.argv.any fun s => s.contains 0#8) = false := by
    rw [List.any_eq_false]
    intro s hs; rw [nz s (hargs.no_nul.1 s hs)]; exact Bool.false_ne_true
  have c3 : (i.envp.any fun s => s.contains 0#8) = false := by
    rw [List.any_eq_false]
    intro s hs; rw [nz s (hargs.no_nul.2.1 s hs)]; exact Bool.false_ne_true
  have c4 : i.execfn.contains 0#8 = false := nz _ hargs.no_nul.2.2
  have c5 : (i.init.stackTop.toNat % Obj.pageSize != 0 || i.init.stackSize == 0 ||
      i.init.stackSize % Obj.pageSize != 0) = false := by
    have e : Obj.pageSize = 4096 := rfl
    have a : i.init.stackTop.toNat % 4096 = 0 := htop.1
    have b : (i.init.stackSize == 0) = false := by
      rw [beq_eq_false_iff_ne]; omega
    rw [e, a, hsz.1, b]; rfl
  have c6 : ¬ i.init.stackSize > i.init.stackTop.toNat := by
    have := hsz.2; unfold top at this; omega
  have c7 : ¬ scriptImg.brkStart.toNat > i.init.stackTop.toNat - i.init.stackSize := by
    have e : scriptImg.brkStart.toNat = 0x1012000 := rfl
    have : botS i = i.init.stackTop.toNat - i.init.stackSize := rfl
    omega
  have c8 : ¬ 16 + alignUp16 (upperRaw i) > i.init.stackSize := by
    have e : top i - i.init.stackSize = botS i := rfl
    have : infoB i = top i - (16 + alignUp16 (upperRaw i)) := rfl
    omega
  have c9 : ¬ (tableB i).length + (infoBytesL i).length > i.init.stackSize := by
    have a := length_stackBytes i hb
    unfold stackBytes at a
    rw [List.length_append] at a
    have e : top i - i.init.stackSize = botS i := rfl
    omega
  have eL : List.length ([0x61#8, 0x61#8, 0x72#8, 0x63#8, 0x68#8, 0x36#8, 0x34#8, 0x00#8]) = 8 := rfl
  have eU : 8 + List.foldl (fun n s => n + s.length + 1) 0 i.argv +
      List.foldl (fun n s => n + s.length + 1) 0 i.envp + (i.execfn ++ [0#8]).length +
      (List.replicate 8 0#8).length = upperRaw i := by
    rw [foldl_len, foldl_len]
    simp [upperRaw]
  have eI : BitVec.ofNat 64 (i.init.stackTop.toNat - (16 + alignUp16 (upperRaw i)))
      = A (infoB i) := rfl
  have eP : A (infoB i) + BitVec.ofNat 64 (16 + (alignUp16 (upperRaw i) - upperRaw i))
      = A (platA i) := by
    rw [add_A]; unfold platA; rw [Nat.add_assoc]
  have eA : A (platA i) + BitVec.ofNat 64 8 = A (argvB i) := add_A _ _
  have eE : A (argvB i) + BitVec.ofNat 64 (strLen i.argv) = A (envpB i) := add_A _ _
  have eX : A (envpB i) + BitVec.ofNat 64 (strLen i.envp) = A (execA i) := add_A _ _
  have eAux := aux_words i hpl hib hex
  have eH : ([BitVec.ofNat 64 i.argv.length] ++ (strAddrs (argvB i) i.argv).map A ++ [0#64]
      ++ (strAddrs (envpB i) i.envp).map A ++ [0#64]) = (headW i).map A := table_words i
  have eW : (if (((headW i ++ auxW i).map A).length % 2 == 0) = true then (headW i ++ auxW i).map A
      else (headW i ++ auxW i).map A ++ [0#64]) = (words i).map A := by
    unfold words rawW
    rw [List.length_map]
    split
    · rfl
    · rw [List.map_append (l₁ := headW i ++ auxW i)]; rfl
  have eT : ((words i).map A).flatMap (Obj.bytesLE 8) = tableB i := by
    unfold tableB; rw [List.flatMap_map]
  have eS : BitVec.ofNat 64 (i.init.stackTop.toNat - (16 + alignUp16 (upperRaw i)) - (tableB i).length)
      = A (sp0 i) := by
    rw [length_tableB]; rfl
  have eB : i.init.auxv.randomBytes ++ List.replicate (alignUp16 (upperRaw i) - upperRaw i) 0#8 ++
      [0x61#8, 0x61#8, 0x72#8, 0x63#8, 0x68#8, 0x36#8, 0x34#8, 0x00#8] ++ strBytes i.argv ++
      strBytes i.envp ++ (i.execfn ++ [0#8]) ++ List.replicate 8 0#8 = infoBytesL i := rfl
  unfold buildInitialStack
  simp only [c1, c2, c3, c4, c5, Bool.false_eq_true, if_false, if_neg c6, if_neg c7, bind,
    Except.bind, pure, Except.pure, eL, eU, if_neg c8, eI, eP, eA, packC_A, eE, eX, eB]
  simp only [eAux, eH, ← List.map_append, eW, eT, if_neg c9, eS]
  rfl

theorem loadState_eq (i : ProcessInputs) (s : St) (hp : ctPre i)
    (h : scriptImg.loadState i = .ok s) : s = loaded i := by
  unfold ElfImage.loadState at h
  rw [build_eq i hp] at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  iterate 3 (split at h; · cases h)
  exact (Except.ok.inj h).symm


end Q770
end

section
-- module Solutions.Q854S.Q770.Start4
/-!
# Startup (q770): the loaded memory
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

variable (i : ProcessInputs)

theorem sub_A (a st : Nat) (ha : a < 2 ^ 64) (hs : st < 2 ^ 64) :
    (A a - A st).toNat = if st ≤ a then a - st else 2 ^ 64 + a - st := by
  rw [BitVec.toNat_sub, A_toNat _ ha, A_toNat _ hs]
  split
  · rw [show 2 ^ 64 - st + a = (a - st) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem segs : scriptImg.segments = [
    sg 0x1000000 { r := true, w := false, x := false } (fileBytes 0x0 0x1000) 0x1000,
    sg 0x1001000 { r := true, w := false, x := true } (fileBytes 0x0 0xe000) 0xe000,
    sg 0x100f000 { r := true, w := true, x := false }
      (fileBytes 0xd000 0xe78 ++ List.replicate 0x188 0#8) 0x1000,
    sg 0x1010000 { r := true, w := true, x := false }
      (fileBytes 0xd000 0xf78 ++ List.replicate 0x1088 0#8) 0x1000] := rfl

theorem find_skip (st : Nat) (perm : Perm) (bs : List (BitVec 8)) (na a : Nat)
    (l : List Snapshot.Region) (ha : a < 2 ^ 64) (hs : st + bs.length < 2 ^ 63)
    (h : a < st ∨ st + bs.length ≤ a) :
    Snapshot.loadCellAt (sg st perm bs na :: l) (A a) = Snapshot.loadCellAt l (A a) := by
  unfold Snapshot.loadCellAt
  rw [List.findSome?_cons]
  have : ¬ (A a - (sg st perm bs na).start).toNat < (sg st perm bs na).bytes.length := by
    show ¬ (A a - A st).toNat < bs.length
    rw [sub_A _ _ ha (by omega)]
    split <;> omega
  simp only [dif_neg this]

theorem find_hit (st : Nat) (perm : Perm) (bs : List (BitVec 8)) (na a : Nat)
    (l : List Snapshot.Region) (ha : a < 2 ^ 64) (h1 : st ≤ a) (h2 : a < st + bs.length) :
    Snapshot.loadCellAt (sg st perm bs na :: l) (A a)
      = some (some (perm, { lazyFree := false, anon := if a - st < na then false else true }),
          bs.getD (a - st) 0#8) := by
  have hst : st < 2 ^ 64 := by omega
  unfold Snapshot.loadCellAt
  rw [List.findSome?_cons]
  have e : (A a - (sg st perm bs na).start).toNat = a - st := by
    show (A a - A st).toNat = a - st
    rw [sub_A _ _ ha hst, if_pos h1]
  have : (A a - (sg st perm bs na).start).toNat < (sg st perm bs na).bytes.length := by
    rw [e]; show a - st < bs.length; omega
  have g : bs.getD (a - st) 0#8 = bs[a - st]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  simp only [dif_pos this]
  rw [g]
  simp only [sg] at e ⊢
  simp only [e]

theorem len_s2 : (fileBytes 0xd000 0xe78 ++ List.replicate 0x188 0#8).length = 0x1000 := by
  rw [List.length_append, len_fileBytes, List.length_replicate]

theorem len_s3 : (fileBytes 0xd000 0xf78 ++ List.replicate 0x1088 0#8).length = 0x2000 := by
  rw [List.length_append, len_fileBytes, List.length_replicate]

theorem getD_pad (o n k j : Nat) :
    (fileBytes o n ++ List.replicate k 0#8).getD j 0#8
      = if j < n then scriptElfAt (o + j) else 0#8 := by
  split
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [len_fileBytes]; exact h),
      ← List.getD_eq_getElem?_getD, getD_fileBytes _ _ _ h]
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [len_fileBytes]; omega),
      List.getElem?_replicate]
    split <;> rfl

/-- The cell of the image-and-stack memory in an image region. -/
theorem cell_image (a : Nat) (h : 0x1000000 ≤ a ∧ a < 0x1012000) :
    Snapshot.loadCellAt (scriptImg.segments ++ [stackReg i]) (A a) =
      if a < 0x1001000 then
        some (some ({ r := true, w := false, x := false }, { lazyFree := false, anon := false }),
          scriptElfAt (a - 0x1000000))
      else if a < 0x100f000 then
        some (some ({ r := true, w := false, x := true }, { lazyFree := false, anon := false }),
          scriptElfAt (a - 0x1001000))
      else if a < 0x1010000 then
        some (some (Perm.rw, { lazyFree := false, anon := false }),
          if a - 0x100f000 < 0xe78 then scriptElfAt (0xd000 + (a - 0x100f000)) else 0#8)
      else
        some (some (Perm.rw, { lazyFree := false, anon := if a - 0x1010000 < 0x1000 then false else true }),
          if a - 0x1010000 < 0xf78 then scriptElfAt (0xd000 + (a - 0x1010000)) else 0#8) := by
  have ha : a < 2 ^ 64 := by omega
  rw [segs]
  simp only [List.cons_append, List.nil_append]
  split
  · rw [find_hit _ _ _ _ _ _ ha (by omega) (by rw [len_fileBytes]; omega)]
    have : a - 0x1000000 < 0x1000 := by omega
    rw [if_pos this, ← Nat.zero_add (a - 0x1000000), getD_fileBytes _ _ _ (by omega)]
    simp only [Nat.zero_add]
  rw [find_skip _ _ _ _ _ _ ha (by rw [len_fileBytes]; omega) (by rw [len_fileBytes]; omega)]
  split
  · rw [find_hit _ _ _ _ _ _ ha (by omega) (by rw [len_fileBytes]; omega)]
    have : a - 0x1001000 < 0xe000 := by omega
    rw [if_pos this, getD_fileBytes _ _ _ this, Nat.zero_add]
  rw [find_skip _ _ _ _ _ _ ha (by rw [len_fileBytes]; omega) (by rw [len_fileBytes]; omega)]
  split
  · rw [find_hit _ _ _ _ _ _ ha (by omega) (by rw [len_s2]; omega)]
    have : a - 0x100f000 < 0x1000 := by omega
    rw [if_pos this, getD_pad]
    rfl
  rw [find_skip _ _ _ _ _ _ ha (by rw [len_s2]; omega) (by rw [len_s2]; omega)]
  rw [find_hit _ _ _ _ _ _ ha (by omega) (by rw [len_s3]; omega), getD_pad]
  rfl

theorem cell_high (a : Nat) (ha : a < 2 ^ 64) (h : 0x1012000 ≤ a) (hs : sp0 i < 2 ^ 64)
    (hl : (stackBytes i).length < 2 ^ 64) :
    Snapshot.loadCellAt (scriptImg.segments ++ [stackReg i]) (A a) =
      if sp0 i ≤ a ∧ a - sp0 i < (stackBytes i).length then
        some (some (Perm.rw, { lazyFree := false, anon := true }), (stackBytes i).getD (a - sp0 i) 0#8)
      else if a < sp0 i ∧ 2 ^ 64 + a - sp0 i < (stackBytes i).length then
        some (some (Perm.rw, { lazyFree := false, anon := true }),
          (stackBytes i).getD (2 ^ 64 + a - sp0 i) 0#8)
      else none := by
  rw [segs]
  simp only [List.cons_append, List.nil_append]
  rw [find_skip _ _ _ _ _ _ ha (by rw [len_fileBytes]; omega) (by rw [len_fileBytes]; omega),
    find_skip _ _ _ _ _ _ ha (by rw [len_fileBytes]; omega) (by rw [len_fileBytes]; omega),
    find_skip _ _ _ _ _ _ ha (by rw [len_s2]; omega) (by rw [len_s2]; omega),
    find_skip _ _ _ _ _ _ ha (by rw [len_s3]; omega) (by rw [len_s3]; omega)]
  unfold Snapshot.loadCellAt
  rw [List.findSome?_cons]
  have e : (A a - (stackReg i).start).toNat
      = if sp0 i ≤ a then a - sp0 i else 2 ^ 64 + a - sp0 i := sub_A _ _ ha hs
  have g : ∀ j (h : j < (stackBytes i).length), (stackBytes i)[j] = (stackBytes i).getD j 0#8 := by
    intro j h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  by_cases hlt : (A a - (stackReg i).start).toNat < (stackReg i).bytes.length
  · simp only [dif_pos hlt]
    have h' : (if sp0 i ≤ a then a - sp0 i else 2 ^ 64 + a - sp0 i) < (stackBytes i).length := by
      rw [← e]; exact hlt
    have gg : (stackReg i).bytes[(A a - (stackReg i).start).toNat]'hlt
        = (stackBytes i).getD (if sp0 i ≤ a then a - sp0 i else 2 ^ 64 + a - sp0 i) 0#8 := by
      rw [← e]; exact g _ hlt
    rw [gg]
    have p : (stackReg i).perm = Perm.rw := rfl
    have n : (stackReg i).nonAnonLen = 0 := rfl
    simp only [p, n, Nat.not_lt_zero, if_false]
    by_cases hc : sp0 i ≤ a
    · rw [if_pos hc] at h' ⊢
      rw [if_pos ⟨hc, h'⟩]
    · rw [if_neg hc] at h' ⊢
      rw [if_neg (fun h => hc h.1), if_pos ⟨by omega, h'⟩]
  · simp only [dif_neg hlt, List.findSome?_nil]
    have h' : ¬ (if sp0 i ≤ a then a - sp0 i else 2 ^ 64 + a - sp0 i) < (stackBytes i).length := by
      rw [← e]; exact hlt
    by_cases hc : sp0 i ≤ a
    · rw [if_pos hc] at h'
      rw [if_neg (fun h => h' h.2), if_neg (fun h => by omega)]
    · rw [if_neg hc] at h'
      rw [if_neg (fun h => hc h.1), if_neg (fun h => h' h.2)]

/-! ## The loaded memory, region by region -/

variable {i}

theorem load_cells (a : BitVec 64) :
    (loadMem i).cells a =
      if (a - A (botS i)).toNat < i.init.stackSize &&
          !((⟨Snapshot.loadCellAt (scriptImg.segments ++ [stackReg i])⟩ : Memory).perm a).mapped then
        some (some (Perm.rw, VmMeta.defaultMeta), 0#8)
      else Snapshot.loadCellAt (scriptImg.segments ++ [stackReg i]) a := rfl

theorem cells_image (hb : Bnds i) (a : Nat) (h : 0x1000000 ≤ a ∧ a < 0x1012000) :
    (loadMem i).cells (A a) = Snapshot.loadCellAt (scriptImg.segments ++ [stackReg i]) (A a) := by
  have h1 := hb.botGe
  have h2 := hb.topLe
  have h3 := hb.sizeLe
  have h4 : botS i = top i - i.init.stackSize := rfl
  have h5 := hb.size
  rw [load_cells, if_neg]
  rw [sub_A _ _ (by omega) (by omega), if_neg (by omega)]
  have : ¬ 2 ^ 64 + a - botS i < i.init.stackSize := by omega
  simp [this]

/-- The stack: zero below `sp`, the initial frame above. -/
theorem cells_stack (hb : Bnds i) (a : Nat) (h : botS i ≤ a ∧ a < top i) :
    ∃ vm : LinuxVmMeta, vm.lazyFree = false ∧ (loadMem i).cells (A a)
      = some (some (Perm.rw, vm),
          if a < sp0 i then 0#8 else (stackBytes i).getD (a - sp0 i) 0#8) := by
  have h1 := hb.botGe
  have h2 := hb.topLe
  have h3 := hb.sizeLe
  have h4 : botS i = top i - i.init.stackSize := rfl
  have h5 := hb.size
  have h6 := hb.low
  have h7 := hb.le
  have h8 := hb.info
  have hlen := length_stackBytes i hb
  have hc := cell_high i a (by omega) (by omega) (by omega) (by omega)
  rw [load_cells]
  by_cases hlt : a < sp0 i
  · have e : Snapshot.loadCellAt (scriptImg.segments ++ [stackReg i]) (A a) = none := by
      rw [hc, if_neg (by omega), if_neg (by omega)]
    refine ⟨VmMeta.defaultMeta, rfl, ?_⟩
    rw [if_pos, if_pos hlt]
    have p : (⟨Snapshot.loadCellAt (scriptImg.segments ++ [stackReg i])⟩ : Memory).perm (A a)
        = none := by
      simp only [Mem.perm]; rw [e]
    rw [p, sub_A _ _ (by omega) (by omega), if_pos h.1]
    have : a - botS i < i.init.stackSize := by omega
    simp [this]
  · have e : Snapshot.loadCellAt (scriptImg.segments ++ [stackReg i]) (A a)
        = some (some (Perm.rw, { lazyFree := false, anon := true }),
            (stackBytes i).getD (a - sp0 i) 0#8) := by
      rw [hc, if_pos (by omega)]
    refine ⟨{ lazyFree := false, anon := true }, rfl, ?_⟩
    rw [if_neg, if_neg hlt, e]
    have p : (⟨Snapshot.loadCellAt (scriptImg.segments ++ [stackReg i])⟩ : Memory).perm (A a)
        = some Perm.rw := by
      simp only [Mem.perm]; rw [e]
    rw [p]
    simp

theorem rw_of_cell {m : Memory} {a : BitVec 64} {vm : LinuxVmMeta} {v : BitVec 8}
    (h : m.cells a = some (some (Perm.rw, vm), v)) (hv : vm.lazyFree = false) :
    IsRw m a ∧ m.read8 a = v := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold Mem.perm; rw [h]
  · unfold Mem.metaReadable; rw [h]
    simp [VmMeta.readable, hv]
  · unfold Mem.read8; rw [h]

theorem ro_of_cell {m : Memory} {a : BitVec 64} {p : Perm} {vm : LinuxVmMeta} {v : BitVec 8}
    (h : m.cells a = some (some (p, vm), v)) (hv : vm.lazyFree = false) :
    m.perm a = some p ∧ m.metaReadable a = true ∧ m.read8 a = v := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Mem.perm; rw [h]
  · unfold Mem.metaReadable; rw [h]
    simp [VmMeta.readable, hv]
  · unfold Mem.read8; rw [h]

theorem load_ro (hb : Bnds i) (a : Nat) (h1 : 0x1000000 ≤ a) (h2 : a < 0x1001000) :
    (loadMem i).perm (A a) = some { r := true, w := false, x := false } ∧
    (loadMem i).metaReadable (A a) = true ∧
    (loadMem i).read8 (A a) = scriptElfAt (a - 0x1000000) := by
  refine ro_of_cell (vm := { lazyFree := false, anon := false }) ?_ rfl
  rw [cells_image hb a ⟨h1, by omega⟩, cell_image i a ⟨h1, by omega⟩, if_pos h2]

theorem load_code (hb : Bnds i) (a : Nat) (h1 : 0x1001000 ≤ a) (h2 : a < 0x100f000) :
    (loadMem i).perm (A a) = some { r := true, w := false, x := true } ∧
    (loadMem i).metaReadable (A a) = true ∧
    (loadMem i).read8 (A a) = scriptElfAt (a - 0x1001000) := by
  refine ro_of_cell (vm := { lazyFree := false, anon := false }) ?_ rfl
  rw [cells_image hb a ⟨by omega, by omega⟩, cell_image i a ⟨by omega, by omega⟩,
    if_neg (by omega), if_pos h2]

theorem load_data (hb : Bnds i) (a : Nat) (h1 : 0x100f000 ≤ a) (h2 : a < 0x1012000) :
    IsRw (loadMem i) (A a) ∧ (loadMem i).read8 (A a) = dataB a := by
  unfold dataB
  by_cases h : a < 0x1010000
  · refine rw_of_cell (vm := { lazyFree := false, anon := false }) ?_ rfl
    rw [cells_image hb a ⟨by omega, h2⟩, cell_image i a ⟨by omega, h2⟩, if_neg (by omega),
      if_neg (by omega), if_pos h, if_pos h]
  · refine rw_of_cell (vm := { lazyFree := false, anon := if a - 0x1010000 < 0x1000 then false else true }) ?_ rfl
    rw [cells_image hb a ⟨by omega, h2⟩, cell_image i a ⟨by omega, h2⟩, if_neg (by omega),
      if_neg (by omega), if_neg h, if_neg h]

theorem load_stack (hb : Bnds i) (a : Nat) (h1 : botS i ≤ a) (h2 : a < top i) :
    IsRw (loadMem i) (A a) ∧
    (loadMem i).read8 (A a)
      = if a < sp0 i then 0#8 else (stackBytes i).getD (a - sp0 i) 0#8 := by
  obtain ⟨vm, hv, h⟩ := cells_stack hb a ⟨h1, h2⟩
  exact rw_of_cell h hv

theorem base (hb : Bnds i) : Base (bs i) (top i) (loadMem i) := by
  have h1 := hb.botGe
  have h2 := hb.topLe
  have h3 := hb.low
  have h4 := hb.le
  have h5 := hb.info
  have eb : bs i = sp0 i - 4096 := rfl
  refine ⟨by omega, by omega, h2, ?_, ?_, ?_⟩
  · intro a ha
    rcases ha with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact (load_data hb a a1 a2).1
    · exact (load_stack hb a (by omega) a2).1
  · intro a a1 a2
    obtain ⟨p, m, r⟩ := load_ro hb a a1 a2
    exact ⟨⟨⟨_, p, rfl⟩, m⟩, r⟩
  · intro j hj
    have e : (0x1001000#64) + BitVec.ofNat 64 j = A (0x1001000 + j) := add_A 0x1001000 j
    obtain ⟨p, _, r⟩ := load_code hb (0x1001000 + j) (by omega) (by omega)
    rw [e]
    exact ⟨p, by rw [r, show 0x1001000 + j - 0x1001000 = j by omega]⟩

/-- Nothing else is mapped. -/
theorem load_mapped (hb : Bnds i) (a : BitVec 64) (h : ((loadMem i).perm a).isSome) :
    (0x1000000 ≤ a.toNat ∧ a.toNat < 0x1012000) ∨ (botS i ≤ a.toNat ∧ a.toNat < top i) := by
  have h1 := hb.botGe
  have h2 := hb.topLe
  have h3 := hb.sizeLe
  have h4 : botS i = top i - i.init.stackSize := rfl
  have h5 := hb.size
  have h6 := hb.low
  have h7 := hb.le
  have h8 := hb.info
  have hlen := length_stackBytes i hb
  have e : A a.toNat = a := ofNat_toNat a
  have hlt := a.isLt
  by_cases c1 : 0x1000000 ≤ a.toNat ∧ a.toNat < 0x1012000
  · exact Or.inl c1
  by_cases c2 : botS i ≤ a.toNat ∧ a.toNat < top i
  · exact Or.inr c2
  exfalso
  have e0 : Snapshot.loadCellAt (scriptImg.segments ++ [stackReg i]) a = none := by
    rw [← e]
    by_cases hh : 0x1012000 ≤ a.toNat
    · rw [cell_high i _ hlt hh (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
    · rw [segs]
      simp only [List.cons_append, List.nil_append]
      have l : a.toNat < 0x1000000 := by omega
      rw [find_skip _ _ _ _ _ _ hlt (by rw [len_fileBytes]; omega) (by rw [len_fileBytes]; omega),
        find_skip _ _ _ _ _ _ hlt (by rw [len_fileBytes]; omega) (by rw [len_fileBytes]; omega),
        find_skip _ _ _ _ _ _ hlt (by rw [len_s2]; omega) (by rw [len_s2]; omega),
        find_skip _ _ _ _ _ _ hlt (by rw [len_s3]; omega) (by rw [len_s3]; omega)]
      unfold Snapshot.loadCellAt
      rw [List.findSome?_cons]
      have hne : ¬ (A a.toNat - (stackReg i).start).toNat < (stackReg i).bytes.length := by
        show ¬ (A a.toNat - A (sp0 i)).toNat < (stackBytes i).length
        rw [sub_A _ _ hlt (by omega), if_neg (by omega)]
        omega
      simp only [dif_neg hne, List.findSome?_nil]
  have c3 : ¬ (a - A (botS i)).toNat < i.init.stackSize := by
    rw [← e, sub_A _ _ hlt (by omega)]
    split <;> omega
  unfold Mem.perm at h
  rw [load_cells, if_neg (by
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    exact fun h => absurd h c3), e0] at h
  cases h

end Q770
end

section
-- module Solutions.Q854S.Q770.Start5
/-!
# Startup (q770): reachability, the system call, the initial stack and data
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Reading words from bytes -/

theorem read64_bytes (m : Memory) (a : Nat) (w : BitVec 64)
    (h : ∀ k, k < 8 → m.read8 (A (a + k)) = w.extractLsb' (8 * k) 8) : m.read64 (A a) = w := by
  have e : ∀ k, k < 8 → m.read8 (A a + BitVec.ofNat 64 k) = w.extractLsb' (8 * k) 8 :=
    fun k hk => by rw [add_A]; exact h k hk
  unfold Mem.read64
  simp only []
  rw [show (0#64) = BitVec.ofNat 64 0 from rfl, show (1#64) = BitVec.ofNat 64 1 from rfl,
    show (2#64) = BitVec.ofNat 64 2 from rfl, show (3#64) = BitVec.ofNat 64 3 from rfl,
    show (4#64) = BitVec.ofNat 64 4 from rfl, show (5#64) = BitVec.ofNat 64 5 from rfl,
    show (6#64) = BitVec.ofNat 64 6 from rfl, show (7#64) = BitVec.ofNat 64 7 from rfl,
    e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega), e 5 (by omega),
    e 6 (by omega), e 7 (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64)) with
    h | h | h | h | h | h | h | h
  all_goals
    repeat' (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [decide_eq_true (by omega), Bool.true_and]
    congr 1
    omega

theorem getD_bytes (ws : List Nat) (j k : Nat) (hj : j < ws.length) (hk : k < 8)
    (rest : List (BitVec 8)) :
    ((ws.flatMap fun w => Obj.bytesLE 8 (A w)) ++ rest).getD (8 * j + k) 0#8
      = (A (ws[j])).extractLsb' (8 * k) 8 := by
  induction ws generalizing j with
  | nil => cases hj
  | cons w ws ih =>
    have len : (Obj.bytesLE 8 (A w)).length = 8 := by simp [Obj.bytesLE]
    rw [List.flatMap_cons, List.append_assoc, List.getD_eq_getElem?_getD]
    cases j with
    | zero =>
      rw [List.getElem?_append_left (by omega), show 8 * 0 + k = k by omega]
      unfold Obj.bytesLE
      rw [List.getElem?_map, List.getElem?_range hk]
      rfl
    | succ j =>
      rw [List.getElem?_append_right (by omega), len,
        show 8 * (j + 1) + k - 8 = 8 * j + k by omega, ← List.getD_eq_getElem?_getD]
      exact ih j (by simpa using hj)

/-! ## The initial stack -/

section Stack

variable {i : ProcessInputs}

/-- The word `j` of the initial stack table. -/
theorem stk (hb : Bnds i) (a j v : Nat) (ha : a = sp0 i + 8 * j) (hj : j < (words i).length)
    (hv : (words i)[j] = v) : (loadMem i).read64 (A a) = A v := by
  subst ha hv
  refine read64_bytes _ _ _ (fun k hk => ?_)
  have h1 := hb.low
  have h2 := hb.le
  have h3 := hb.info
  have h4 : sp0 i = infoB i - 8 * (words i).length := rfl
  have h5 : botS i ≤ sp0 i := by omega
  rw [(load_stack hb (sp0 i + 8 * j + k) (by omega) (by omega)).2, if_neg (by omega),
    show sp0 i + 8 * j + k - sp0 i = 8 * j + k by omega]
  exact getD_bytes _ _ _ hj hk _

end Stack

/-! ## The initial data -/

theorem init64 {i : ProcessInputs} (hb : Bnds i) (a : Nat) (v : BitVec 64)
    (ha : 0x100f000 ≤ a ∧ a + 8 ≤ 0x1012000)
    (h : ∀ k, k < 8 → dataB (a + k) = v.extractLsb' (8 * k) 8) :
    (loadMem i).read64 (A a) = v := by
  refine read64_bytes _ _ _ (fun k hk => ?_)
  rw [(load_data hb (a + k) (by omega) (by omega)).2]
  exact h k hk

end Q770
end

section
-- module Solutions.Q854S.Q770.Start13
/-!
# Startup (q770): the loaded memory, its words and strings
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Little-endian reads -/

theorem readLe_lt (m : Memory) : ∀ (n : Nat) (a : BitVec 64), readLe m a n < 256 ^ n := by
  intro n
  induction n with
  | zero => intro a; simp [readLe]
  | succ n ih =>
    intro a
    have h0 := (m.read8 a).isLt
    have h1 := ih (a + 1#64)
    show (m.read8 a).toNat + 256 * readLe m (a + 1#64) n < _
    rw [Nat.pow_succ]; omega

theorem readLe_byte (m : Memory) : ∀ (n : Nat) (a : BitVec 64) (k : Nat), k < n →
    (m.read8 (a + BitVec.ofNat 64 k)).toNat = readLe m a n / 256 ^ k % 256 := by
  intro n
  induction n with
  | zero => intro a k h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro a k h
    have h0 := (m.read8 a).isLt
    show _ = ((m.read8 a).toNat + 256 * readLe m (a + 1#64) n) / 256 ^ k % 256
    cases k with
    | zero =>
      rw [show a + BitVec.ofNat 64 0 = a by simp, Nat.pow_zero, Nat.div_one]
      omega
    | succ k =>
      have e : a + BitVec.ofNat 64 (k + 1) = (a + 1#64) + BitVec.ofNat 64 k := by
        rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 k)]
      rw [e, ih (a + 1#64) k (by omega), Nat.pow_succ, Nat.mul_comm (256 ^ k),
        ← Nat.div_div_eq_div_mul]
      have q : ((m.read8 a).toNat + 256 * readLe m (a + 1#64) n) / 256
          = readLe m (a + 1#64) n := by omega
      rw [q]

theorem readLe8 (m : Memory) (a : Nat) : readLe m (A a) 8 = (m.read64 (A a)).toNat := by
  have lt : readLe m (A a) 8 < 2 ^ 64 := readLe_lt m 8 (A a)
  have key : m.read64 (A a) = BitVec.ofNat 64 (readLe m (A a) 8) := by
    refine read64_bytes _ _ _ (fun k hk => ?_)
    apply BitVec.eq_of_toNat_eq
    have e := readLe_byte m 8 (A a) k hk
    rw [add_A] at e
    rw [e, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt,
      Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  rw [key, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt lt).symm

theorem readLe_zero (m : Memory) (a n : Nat) (h : ∀ k, k < n → m.read8 (A (a + k)) = 0#8) :
    readLe m (A a) n = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have e : A a + 1#64 = A (a + 1) := A_add a 1 (by omega)
    have h0 : m.read8 (A a) = 0#8 := h 0 (by omega)
    simp only [readLe, e, h0]
    rw [ih (a + 1) (fun k hk => by
      rw [show a + 1 + k = a + (k + 1) by omega]; exact h _ (by omega))]
    rfl

/-! ## Lists -/

theorem cstr_prefix (s : List (BitVec 8)) :
    (s.takeWhile (· ≠ 0#8)).length ≤ s.length ∧
    ∀ k ≤ (s.takeWhile (· ≠ 0#8)).length,
      (s ++ [0#8])[k]? = (s.takeWhile (· ≠ 0#8) ++ [0#8])[k]? := by
  induction s with
  | nil => exact ⟨Nat.le_refl _, fun k _ => rfl⟩
  | cons x s ih =>
    by_cases c : x = 0#8
    · subst c
      refine ⟨by simp, fun k hk => ?_⟩
      simp at hk
      subst hk
      rfl
    · have t : (x :: s).takeWhile (· ≠ 0#8) = x :: s.takeWhile (· ≠ 0#8) := by
        rw [List.takeWhile_cons, if_pos (by simpa using c)]
      rw [t]
      refine ⟨by simpa using ih.1, fun k hk => ?_⟩
      cases k with
      | zero => rfl
      | succ k =>
        simp only [List.cons_append, List.getElem?_cons_succ]
        exact ih.2 k (by simpa using hk)

theorem strBytes_get (l : List (List (BitVec 8))) (j k : Nat) (hj : j < l.length)
    (hk : k ≤ (l[j]).length) :
    (strBytes l)[strLen (l.take j) + k]? = (l[j] ++ [0#8])[k]? := by
  induction l generalizing j with
  | nil => cases hj
  | cons s l ih =>
    have e : strBytes (s :: l) = (s ++ [0#8]) ++ strBytes l := rfl
    rw [e]
    cases j with
    | zero =>
      have z : strLen (List.take 0 (s :: l)) = 0 := rfl
      simp only [List.getElem_cons_zero] at hk ⊢
      rw [z, Nat.zero_add, List.getElem?_append_left (by simp; omega)]
    | succ j =>
      have z : strLen (List.take (j + 1) (s :: l)) = s.length + 1 + strLen (l.take j) := by
        simp [strLen]
      simp only [List.getElem_cons_succ] at hk ⊢
      rw [z, List.getElem?_append_right (by simp; omega)]
      rw [show s.length + 1 + strLen (l.take j) + k - (s ++ [0#8]).length = strLen (l.take j) + k by
        simp; omega]
      exact ih j (by simpa using hj) hk

theorem strLen_get (l : List (List (BitVec 8))) (j : Nat) (hj : j < l.length) :
    strLen (l.take j) + (l[j]).length + 1 ≤ strLen l := by
  induction l generalizing j with
  | nil => cases hj
  | cons s l ih =>
    cases j with
    | zero =>
      have z : strLen (List.take 0 (s :: l)) = 0 := rfl
      have c : strLen (s :: l) = s.length + 1 + strLen l := by simp [strLen]
      simp only [List.getElem_cons_zero]
      omega
    | succ j =>
      have z : strLen (List.take (j + 1) (s :: l)) = s.length + 1 + strLen (l.take j) := by
        simp [strLen]
      have c : strLen (s :: l) = s.length + 1 + strLen l := by simp [strLen]
      have := ih j (by simpa using hj)
      simp only [List.getElem_cons_succ]
      omega

theorem length_le_strLen (l : List (List (BitVec 8))) : l.length ≤ strLen l := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons s l ih =>
    have c : strLen (s :: l) = s.length + 1 + strLen l := by simp [strLen]
    rw [List.length_cons]; omega

theorem pairs_get (l : List (Nat × Nat)) (t : Nat) (h : t < l.length) :
    (l.flatMap fun (p : Nat × Nat) => [p.1, p.2])[2 * t]? = some (l[t]).1 ∧
    (l.flatMap fun (p : Nat × Nat) => [p.1, p.2])[2 * t + 1]? = some (l[t]).2 := by
  induction l generalizing t with
  | nil => cases h
  | cons p l ih =>
    cases t with
    | zero => exact ⟨rfl, rfl⟩
    | succ t =>
      obtain ⟨a, b⟩ := ih t (by simpa using h)
      refine ⟨?_, ?_⟩
      · rw [show 2 * (t + 1) = 2 * t + 1 + 1 by omega]; exact a
      · rw [show 2 * (t + 1) + 1 = 2 * t + 1 + 1 + 1 by omega]; exact b

/-! ## The initial stack -/

section

variable {i : ProcessInputs}

/-- The envelope of the stack. -/
theorem layout (hb : Bnds i) :
    2 ^ 38 ≤ botS i ∧ botS i + 2 ^ 20 + 2 ^ 15 ≤ sp0 i ∧ sp0 i + 64 ≤ infoB i ∧
    infoB i + 16 + alignUp16 (upperRaw i) = top i ∧ top i ≤ 2 ^ 48 ∧ sp0 i % 16 = 0 ∧
    upperRaw i ≤ alignUp16 (upperRaw i) ∧ infoB i + 16 ≤ platA i ∧ argvB i = platA i + 8 ∧
    envpB i = argvB i + strLen i.argv ∧
    argvB i + strLen i.argv + strLen i.envp + i.execfn.length + 1 + 8 = top i ∧
    sp0 i + 8 * (words i).length = infoB i ∧ (rawW i).length ≤ (words i).length := by
  have h1 := hb.botGe
  have h2 := hb.low
  have h3 := hb.le
  have h4 := hb.info
  have h5 := hb.topLe
  have h6 := hb.al
  have hu : upperRaw i = 8 + strLen i.argv + strLen i.envp + (i.execfn.length + 1) + 8 := rfl
  have a : upperRaw i ≤ alignUp16 (upperRaw i) := by unfold alignUp16; omega
  have p : platA i = infoB i + 16 + (alignUp16 (upperRaw i) - upperRaw i) := rfl
  have av : argvB i = platA i + 8 := rfl
  have ev : envpB i = argvB i + strLen i.argv := rfl
  have s : sp0 i = infoB i - 8 * (words i).length := rfl
  have w := length_words i
  exact ⟨h1, h2, h3, h4, h5, h6, a, by omega, av, ev, by omega, by omega, by omega⟩

/-- Word `j` of the table, given by the unpadded list. -/
theorem stkW (hb : Bnds i) (a j v : Nat) (ha : a = sp0 i + 8 * j) (hv : (rawW i)[j]? = some v) :
    (loadMem i).read64 (A a) = A v := by
  obtain ⟨hj, e⟩ := List.getElem?_eq_some_iff.1 hv
  have w : (words i)[j]? = some v := by
    unfold words
    split
    · exact hv
    · rw [List.getElem?_append_left hj]; exact hv
  obtain ⟨hj', e'⟩ := List.getElem?_eq_some_iff.1 w
  exact stk hb a j v ha hj' e'

theorem raw_head (j v : Nat) (h : (headW i)[j]? = some v) : (rawW i)[j]? = some v := by
  obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.1 h
  unfold rawW; rw [List.getElem?_append_left hj]; exact h

theorem raw_aux (j v : Nat) (h : (auxW i)[j]? = some v) :
    (rawW i)[(headW i).length + j]? = some v := by
  unfold rawW; rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact h

theorem headW_eq : headW i = i.argv.length ::
    (strAddrs (argvB i) i.argv ++ 0 :: (strAddrs (envpB i) i.envp ++ [0])) := by
  simp [headW]

theorem head_argc : (headW i)[0]? = some i.argv.length := by
  rw [headW_eq]; rfl

theorem head_argv (j : Nat) (hj : j < i.argv.length) :
    (headW i)[j + 1]? = some (strAddr (argvB i) i.argv j) := by
  rw [headW_eq, List.getElem?_cons_succ,
    List.getElem?_append_left (by rw [length_strAddrs]; exact hj),
    List.getElem?_eq_getElem (by rw [length_strAddrs]; exact hj), getElem_strAddrs _ _ _ hj]

theorem head_argv_end : (headW i)[i.argv.length + 1]? = some 0 := by
  rw [headW_eq, List.getElem?_cons_succ,
    List.getElem?_append_right (by rw [length_strAddrs]; exact Nat.le_refl _),
    length_strAddrs, Nat.sub_self]
  rfl

theorem head_envp (j : Nat) (hj : j < i.envp.length) :
    (headW i)[i.argv.length + 2 + j]? = some (strAddr (envpB i) i.envp j) := by
  rw [headW_eq, show i.argv.length + 2 + j = (i.argv.length + 1 + j) + 1 by omega,
    List.getElem?_cons_succ,
    List.getElem?_append_right (by rw [length_strAddrs]; omega), length_strAddrs,
    show i.argv.length + 1 + j - i.argv.length = j + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_left (by rw [length_strAddrs]; exact hj),
    List.getElem?_eq_getElem (by rw [length_strAddrs]; exact hj), getElem_strAddrs _ _ _ hj]

theorem head_envp_end : (headW i)[i.argv.length + 2 + i.envp.length]? = some 0 := by
  rw [headW_eq, show i.argv.length + 2 + i.envp.length
      = (i.argv.length + 1 + i.envp.length) + 1 by omega,
    List.getElem?_cons_succ,
    List.getElem?_append_right (by rw [length_strAddrs]; omega), length_strAddrs,
    show i.argv.length + 1 + i.envp.length - i.argv.length = i.envp.length + 1 by omega,
    List.getElem?_cons_succ,
    List.getElem?_append_right (by rw [length_strAddrs]; exact Nat.le_refl _),
    length_strAddrs, Nat.sub_self]
  rfl

theorem aux_get (t : Nat) (h : t < (auxPairs i).length) :
    (auxW i)[2 * t]? = some ((auxPairs i)[t]).1 ∧
    (auxW i)[2 * t + 1]? = some ((auxPairs i)[t]).2 := by
  have := pairs_get (auxPairs i ++ [(0, 0)]) t (by simp; omega)
  simp only [List.getElem_append_left h] at this
  exact this

theorem aux_end : (auxW i)[2 * (auxPairs i).length]? = some 0 := by
  have := (pairs_get (auxPairs i ++ [(0, 0)]) (auxPairs i).length (by simp)).1
  simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem_cons_zero] at this
  exact this

theorem length_auxPairs : (auxPairs i).length = 18 + i.init.auxv.extra.length := by
  simp [auxPairs]; omega

/-- A byte above the table. -/
theorem info_byte (hb : Bnds i) (a : Nat) (h1 : infoB i ≤ a) (h2 : a < top i) :
    (loadMem i).read8 (A a) = (infoBytesL i).getD (a - infoB i) 0#8 := by
  obtain ⟨_, l2, l3, _, _, _, _, _, _, _, _, l12, _⟩ := layout hb
  have lt := length_tableB i
  rw [(load_stack hb a (by omega) h2).2, if_neg (by omega)]
  unfold stackBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    show a - sp0 i - (tableB i).length = a - infoB i by omega, ← List.getD_eq_getElem?_getD]

/-- A byte of `argv[j]`'s C string. -/
theorem argv_byte (hb : Bnds i) (j k : Nat) (hj : j < i.argv.length)
    (hk : k ≤ (i.argv[j]).length) :
    some ((loadMem i).read8 (A (strAddr (argvB i) i.argv j + k))) = (i.argv[j] ++ [0#8])[k]? := by
  obtain ⟨_, _, _, l4, _, _, l7, l8, l9, l10, l11, _, _⟩ := layout hb
  have sg := strLen_get i.argv j hj
  have e : strAddr (argvB i) i.argv j = argvB i + strLen (i.argv.take j) := rfl
  have p : platA i = infoB i + 16 + (alignUp16 (upperRaw i) - upperRaw i) := rfl
  rw [info_byte hb _ (by omega) (by omega)]
  have off : strAddr (argvB i) i.argv j + k - infoB i
      = (i.init.auxv.randomBytes ++ List.replicate (alignUp16 (upperRaw i) - upperRaw i) 0#8 ++
        [0x61#8, 0x61#8, 0x72#8, 0x63#8, 0x68#8, 0x36#8, 0x34#8, 0x00#8]).length
        + (strLen (i.argv.take j) + k) := by
    simp only [List.length_append, List.length_replicate, hb.rnd, List.length_cons,
      List.length_nil]
    omega
  have lb := length_strBytes i.argv
  have inb : strLen (i.argv.take j) + k < (strBytes i.argv).length := by omega
  have eb : infoBytesL i = (i.init.auxv.randomBytes
      ++ List.replicate (alignUp16 (upperRaw i) - upperRaw i) 0#8 ++
        [0x61#8, 0x61#8, 0x72#8, 0x63#8, 0x68#8, 0x36#8, 0x34#8, 0x00#8]) ++ (strBytes i.argv ++
      (strBytes i.envp ++ (i.execfn ++ [0#8]) ++ List.replicate 8 0#8)) := by
    unfold infoBytesL
    simp only [List.append_assoc]
  rw [eb, off, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left inb, ← strBytes_get i.argv j k hj hk,
    List.getElem?_eq_getElem inb, Option.getD_some]

end

/-! ## What startup reads from the image -/

theorem data_zero (a : Nat) (h : 0x1010f78 ≤ a) : dataB a = 0#8 := by
  unfold dataB
  rw [if_neg (by omega), if_neg (by omega)]

theorem got64 {i : ProcessInputs} (hb : Bnds i) (a : Nat) (v : BitVec 64)
    (ha : 0x100f000 ≤ a ∧ a + 8 ≤ 0x1012000)
    (h : ∀ k : Fin 8, dataB (a + k.val) = v.extractLsb' (8 * k.val) 8) :
    (loadMem i).read64 (A a) = v := init64 hb a v ha (fun k hk => h ⟨k, hk⟩)

theorem zero64 {i : ProcessInputs} (hb : Bnds i) (a : Nat)
    (ha : 0x1010f78 ≤ a ∧ a + 8 ≤ 0x1012000) : (loadMem i).read64 (A a) = A 0 :=
  init64 hb a _ (by omega) (fun k _ => by rw [data_zero _ (by omega)]; simp [A])

theorem read32_of (m : Memory) (a : BitVec 64) (v : BitVec 32) (b0 b1 b2 b3 : BitVec 8)
    (e0 : m.read8 a = b0) (e1 : m.read8 (a + 1#64) = b1) (e2 : m.read8 (a + 2#64) = b2)
    (e3 : m.read8 (a + 3#64) = b3) (h : b3 ++ b2 ++ b1 ++ b0 = v) : m.read32 a = v := by
  have z : m.read8 (a + 0#64) = b0 := by rw [BitVec.add_zero]; exact e0
  unfold Mem.read32
  simp only []
  rw [z, e1, e2, e3]
  exact h

theorem ro32 {i : ProcessInputs} (hb : Bnds i) (a : Nat) (v : BitVec 32)
    (ha : 0x1000000 ≤ a ∧ a + 4 ≤ 0x1001000)
    (h : ∀ k : Fin 4, scriptElfAt (a - 0x1000000 + k.val) = v.extractLsb' (8 * k.val) 8) :
    (loadMem i).read32 (A a) = v := by
  have e : ∀ k, (hk : k < 4) → (loadMem i).read8 (A (a + k)) = v.extractLsb' (8 * k) 8 :=
    fun k hk => by
      rw [(load_ro hb (a + k) (by omega) (by omega)).2.2,
        show a + k - 0x1000000 = a - 0x1000000 + k by omega]
      exact h ⟨k, hk⟩
  refine read32_of _ _ _ (v.extractLsb' 0 8) (v.extractLsb' 8 8) (v.extractLsb' 16 8)
    (v.extractLsb' 24 8) (e 0 (by omega)) ?_ ?_ ?_ (by bv_decide)
  · rw [show (1#64) = BitVec.ofNat 64 1 from rfl, add_A]; exact e 1 (by omega)
  · rw [show (2#64) = BitVec.ofNat 64 2 from rfl, add_A]; exact e 2 (by omega)
  · rw [show (3#64) = BitVec.ofNat 64 3 from rfl, add_A]; exact e 3 (by omega)

theorem ro64 {i : ProcessInputs} (hb : Bnds i) (a : Nat) (v : BitVec 64)
    (ha : 0x1000000 ≤ a ∧ a + 8 ≤ 0x1001000)
    (h : ∀ k : Fin 8, scriptElfAt (a - 0x1000000 + k.val) = v.extractLsb' (8 * k.val) 8) :
    (loadMem i).read64 (A a) = v := by
  refine read64_bytes _ _ _ (fun k hk => ?_)
  rw [(load_ro hb (a + k) (by omega) (by omega)).2.2,
    show a + k - 0x1000000 = a - 0x1000000 + k by omega]
  exact h ⟨k, hk⟩

theorem loadedOK {i : ProcessInputs} (hb : Bnds i) : Loaded (loadMem i) where
  g18 := (base hb |>.rw 0x100fe18 (Or.inl (by omega))) |> fun _ =>
    (OK.refl (bs i) (loadMem i)).canRead (base hb) _ 8 (by omega)
  g20 := (OK.refl (bs i) (loadMem i)).canRead (base hb) _ 8 (by omega)
  g28 := got64 hb _ _ (by omega) (by decide +kernel)
  g58 := got64 hb _ _ (by omega) (by decide +kernel)
  g60 := got64 hb _ _ (by omega) (by decide +kernel)
  got := ⟨got64 hb _ _ (by omega) (by decide +kernel), got64 hb _ _ (by omega) (by decide +kernel),
    got64 hb _ _ (by omega) (by decide +kernel)⟩
  dat :=
    { dyn := got64 hb _ _ (by omega) (by decide +kernel)
      stk := by
        have e : ∀ k, k < 4 → (loadMem i).read8 (A (0x1010f68 + k)) = dataB (0x1010f68 + k) :=
          fun k hk => (load_data hb _ (by omega) (by omega)).2
        refine read32_of _ _ _ 0#8 0#8 2#8 0#8
          ((e 0 (by omega)).trans (by decide +kernel)) ?_ ?_ ?_ (by decide +kernel)
        · rw [show (1#64) = BitVec.ofNat 64 1 from rfl, add_A]
          exact (e 1 (by omega)).trans (by decide +kernel)
        · rw [show (2#64) = BitVec.ofNat 64 2 from rfl, add_A]
          exact (e 2 (by omega)).trans (by decide +kernel)
        · rw [show (3#64) = BitVec.ofNat 64 3 from rfl, add_A]
          exact (e 3 (by omega)).trans (by decide +kernel)
      head := zero64 hb _ (by omega)
      cnt := zero64 hb _ (by omega)
      tls1 := zero64 hb _ (by omega)
      tls3 := zero64 hb _ (by omega)
      tls4 := zero64 hb _ (by omega) }
  hdr :=
    { t0 := ro32 hb _ _ (by omega) (by decide +kernel)
      t1 := ro32 hb _ _ (by omega) (by decide +kernel)
      t2 := ro32 hb _ _ (by omega) (by decide +kernel)
      t3 := ro32 hb _ _ (by omega) (by decide +kernel)
      t4 := ro32 hb _ _ (by omega) (by decide +kernel)
      t5 := ro32 hb _ _ (by omega) (by decide +kernel)
      t6 := ro32 hb _ _ (by omega) (by decide +kernel)
      t7 := ro32 hb _ _ (by omega) (by decide +kernel)
      v0 := ro64 hb _ _ (by omega) (by decide +kernel)
      s7 := ro64 hb _ _ (by omega) (by decide +kernel) }

/-! ## The `auxv` values -/

theorem auxF_append (l l' : List (Nat × Nat)) (f : Nat → Nat) :
    auxF f (l ++ l') = auxF (auxF f l) l' := by
  induction l generalizing f with
  | nil => rfl
  | cons p l ih => exact ih _

theorem auxF_notMem (l : List (Nat × Nat)) (f : Nat → Nat) (j : Nat) (h : ∀ p ∈ l, p.1 ≠ j) :
    auxF f l j = f j := by
  induction l generalizing f with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨t, v⟩ := p
    have h0 : t ≠ j := h (t, v) List.mem_cons_self
    show auxF _ l j = f j
    rw [ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq)), if_neg (Ne.symm h0)]

end Q770
end

section
-- module Solutions.Q854S.Q770.Start14
/-!
# Startup (q770): `MainEntry_v2` at the end of the run
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

theorem ne_of_takeWhile (l : List (BitVec 8)) :
    ∀ x ∈ l.takeWhile (· ≠ 0#8), x ≠ 0#8 := by
  induction l with
  | nil => intro x h; cases h
  | cons y l ih =>
    intro x h
    rw [List.takeWhile_cons] at h
    split at h
    · rename_i c
      rcases List.mem_cons.1 h with e | e
      · subst e; simpa using c
      · exact ih x e
    · cases h

theorem inRange_A {b n : Nat} (hb : b < 2 ^ 64) {a : BitVec 64} (h : InRange (A b) n a) :
    A a.toNat = a ∧ b ≤ a.toNat ∧ a.toNat < b + n := by
  unfold InRange at h
  rw [A_toNat b hb] at h
  exact ⟨ofNat_toNat a, h.1, h.2⟩

namespace Env

variable {i : ProcessInputs} {m : Memory}

theorem sp_bs (h : Env i m) : sp0 i = bs i + 4096 ∧ 2 ^ 38 ≤ bs i ∧ 2 ^ 38 ≤ sp0 i := by
  obtain ⟨l1, l2, _⟩ := layout h.hb
  have : bs i = sp0 i - 4096 := rfl
  omega

theorem rw (h : Env i m) {a : BitVec 64} (r : IsRw (loadMem i) a) : IsRw m a :=
  ⟨by rw [h.final.ok.1]; exact r.1,
    by rw [metaReadable_eq (loadMem i) m a (h.final.ok.2.1 a)]; exact r.2⟩

theorem readable {a : BitVec 64} (r : IsRw m a) : IsReadable m a := ⟨⟨_, r.1, rfl⟩, r.2⟩

theorem rwD (h : Env i m) (a : Nat) (h1 : 0x100f000 ≤ a) (h2 : a < 0x1012000) : IsRw m (A a) :=
  h.rw (load_data h.hb a h1 h2).1

theorem rwS (h : Env i m) (a : Nat) (h1 : sp0 i - 4096 ≤ a) (h2 : a < top i) : IsRw m (A a) := by
  obtain ⟨_, l2, _⟩ := layout h.hb
  exact h.rw (load_stack h.hb a (by omega) h2).1

theorem rwR (h : Env i m) {b n : Nat} (h1 : 0x100f000 ≤ b) (h2 : b + n ≤ 0x1012000)
    {a : BitVec 64} (r : InRange (A b) n a) : IsRw m a := by
  obtain ⟨e, c1, c2⟩ := inRange_A (by omega) r
  rw [← e]; exact h.rwD _ (by omega) (by omega)

theorem byte (h : Env i m) (a : Nat) (h1 : 0x100f000 ≤ a) (h2 : a < 0x1012000)
    (u : Unt2 (bs i) a) : m.read8 (A a) = dataB a := by
  rw [h.final.keep a (by omega) u]
  exact (load_data h.hb a h1 h2).2

theorem unt (h : Env i m) (a : Nat) (ha : a < 0x1012000)
    (c : (a < 0x1010f68) ∨ (0x1010f6c ≤ a ∧ a < 0x1010f78) ∨ (0x1010f79 ≤ a ∧ a < 0x1010f80) ∨
      (0x1010f88 ≤ a ∧ a < 0x1010f90) ∨ (0x1010fb0 ≤ a ∧ a < 0x1010fe8) ∨
      (0x1011000 ≤ a ∧ a < 0x1011080) ∨ (0x10110b8 ≤ a ∧ a < 0x1011100) ∨
      (0x1011108 ≤ a ∧ a < 0x1011120) ∨ (0x1011128 ≤ a ∧ a < 0x1011148) ∨
      (0x1011150 ≤ a ∧ a < 0x1011160) ∨ (0x1011168 ≤ a ∧ a < 0x10111f0) ∨ (0x1011218 ≤ a)) :
    Unt2 (bs i) a := by
  have := h.sp_bs
  unfold Unt2 Unt
  omega

theorem zero (h : Env i m) (a : Nat) (h1 : 0x1010f78 ≤ a) (h2 : a < 0x1012000)
    (u : Unt2 (bs i) a) : m.read8 (A a) = 0#8 := by
  rw [h.byte a (by omega) h2 u, data_zero a h1]

theorem dat (h : Env i m) (n a : Nat) (h1 : 0x100f000 ≤ a) (h2 : a + n ≤ 0x1012000)
    (u : ∀ k < n, Unt2 (bs i) (a + k)) : readLe m (A a) n = datV n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have e : A a + 1#64 = A (a + 1) := A_add a 1 (by omega)
    have h0 : m.read8 (A a) = dataB a := h.byte a h1 (by omega) (u 0 (by omega))
    show _ + 256 * readLe m (A a + 1#64) n = _ + 256 * datV n (a + 1)
    rw [h0, e, ih (a + 1) (by omega) (by omega) (fun k hk => by
      rw [show a + 1 + k = a + (k + 1) by omega]; exact u _ (by omega))]

theorem stk8 (h : Env i m) (a : Nat) (h1 : sp0 i ≤ a) (h2 : a < 2 ^ 64) :
    m.read8 (A a) = (loadMem i).read8 (A a) := by
  have := h.sp_bs
  refine h.final.keep a h2 ?_
  unfold Unt2 Unt
  omega

theorem word (h : Env i m) (a j v : Nat) (ha : a = sp0 i + 8 * j) (hv : (rawW i)[j]? = some v) :
    readLe m (A a) 8 = (A v).toNat := by
  obtain ⟨_, _, _, _, l5, _, _, _, _, _, _, l12, l13⟩ := layout h.hb
  obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.1 hv
  rw [readLe8, h.final.stack a (by omega) (by omega), stkW h.hb a j v ha hv]

end Env

/-! ## `argv` -/

section

variable {i : ProcessInputs} {m : Memory}

theorem argP_bounds (hb : Bnds i) (j : Nat) (hj : j < i.argv.length) :
    sp0 i ≤ argP i j ∧ argP i j + (i.argv[j]).length + 1 ≤ top i := by
  obtain ⟨_, _, l3, _, _, _, _, l8, l9, _, l11, _, _⟩ := layout hb
  have := strLen_get i.argv j hj
  have e : argP i j = argvB i + strLen (i.argv.take j) := rfl
  omega

theorem argv_cstr (h : Env i m) (j : Nat) (hj : j < i.argv.length) :
    CStrAt m (A (argP i j)) ((i.argv[j]).takeWhile (· ≠ 0#8)) := by
  have b := argP_bounds h.hb j hj
  obtain ⟨_, _, _, _, l5, _⟩ := layout h.hb
  obtain ⟨pl, pg⟩ := cstr_prefix (i.argv[j])
  have et : (A (argP i j)).toNat = argP i j := A_toNat _ (by omega)
  refine ⟨by omega, ?_, ?_, ?_⟩
  · exact ne_of_takeWhile _
  · refine List.ext_getElem? (fun k => ?_)
    have hl : (ChachaPolyCt.readBytes m (A (argP i j))
        (((i.argv[j]).takeWhile (· ≠ 0#8)).length + 1)).length
        = ((i.argv[j]).takeWhile (· ≠ 0#8)).length + 1 := by
      simp [ChachaPolyCt.readBytes]
    by_cases hk : k ≤ ((i.argv[j]).takeWhile (· ≠ 0#8)).length
    · rw [← pg k hk]
      unfold ChachaPolyCt.readBytes
      rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some, add_A,
        h.stk8 _ (by omega) (by omega)]
      exact argv_byte h.hb j k hj (by omega)
    · have h1 : (((i.argv[j]).takeWhile (· ≠ 0#8)) ++ [0#8]).length ≤ k := by
        rw [List.length_append, List.length_singleton]; omega
      rw [List.getElem?_eq_none (by rw [hl]; omega), List.getElem?_eq_none h1]
  · intro t ht
    rw [add_A]
    exact Env.readable (h.rwS _ (by omega) (by omega))

theorem mainArgv (h : Env i m) (s : St) (hm : s.mem = m) (h1 : s.regs.read 1 = A (sp0 i + 8))
    (hsp : s.sp = A (sp0 i - 48)) : MainArgv s i.argv := by
  obtain ⟨_, l2, l3, l4, l5, _, _, _, _, _, _, l12, l13⟩ := layout h.hb
  have eR : (rawW i).length = (headW i).length + (auxW i).length := by
    unfold rawW; rw [List.length_append]
  have eH := length_headW i
  have esp : s.sp.toNat = sp0 i - 48 := by rw [hsp, A_toNat _ (by omega)]
  have ex : (A (sp0 i + 8)).toNat = sp0 i + 8 := A_toNat _ (by omega)
  refine ⟨(List.range i.argv.length).map (fun j => A (argP i j)), by simp, ?_⟩
  simp only [h1, hm]
  refine ⟨?_, by omega, by omega, ?_, ?_⟩
  · rw [add_A, h.word _ (i.argv.length + 1) 0 (by omega) (raw_head _ _ head_argv_end)]
    rfl
  · intro t ht
    rw [add_A]
    exact Env.readable (h.rwS _ (by omega) (by omega))
  · intro j hj
    have hj' : j < i.argv.length := by simpa using hj
    have b := argP_bounds h.hb j hj'
    have eg : ((List.range i.argv.length).map (fun j => A (argP i j)))[j]'hj = A (argP i j) := by
      simp
    have ed : i.argv.getD j [] = i.argv[j] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
    have et : (A (argP i j)).toNat = argP i j := A_toNat _ (by omega)
    have pl := (cstr_prefix (i.argv[j])).1
    rw [eg, ed]
    refine ⟨?_, argv_cstr h j hj', by omega, by omega⟩
    rw [add_A, h.word _ (j + 1) (argP i j) (by omega) (raw_head _ _ (head_argv j hj'))]

end

/-! ## The `auxv` pairs -/

theorem auxPairs_bounds {i : ProcessInputs} (h : ctPre i) (p : Nat × Nat) (hp : p ∈ auxPairs i) :
    p.1 ≠ 0 ∧ p.1 < 2 ^ 64 ∧ p.2 < 2 ^ 64 ∧ (p.1 = 25 → p.2 = infoB i) := by
  have hb := bnds i h
  obtain ⟨_, l2, l3, l4, l5, _, _, l8, l9, l10, l11, _, _⟩ := layout hb
  obtain ⟨⟨_, ⟨haux, _⟩, _⟩, _⟩ := h
  have ex : execA i = envpB i + strLen i.envp := rfl
  unfold auxPairs at hp
  rcases List.mem_append.1 hp with c | c
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at c
    rcases c with c | c | c | c | c | c | c | c | c | c | c | c | c | c | c | c | c | c
    all_goals
      subst c
      refine ⟨by omega, by omega, ?_, fun e => ?_⟩
      · first
          | exact BitVec.isLt _
          | (dsimp only; omega)
      · first
          | rfl
          | (dsimp only at e; omega)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 c
    obtain ⟨f1, f2⟩ := haux.extra_fresh.2 q hq
    refine ⟨?_, q.1.isLt, q.2.isLt, fun e => ?_⟩
    · intro e
      exact f2 (BitVec.eq_of_toNat_eq e)
    · have : q.1 = 25#64 := BitVec.eq_of_toNat_eq e
      exact absurd (this ▸ f1) (by decide)

end Q770
end

section
-- module Solutions.Q854S.Q770.Start15
/-!
# Startup (q770): assembly of `SingleStart`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## The loaded state satisfies `ImageLoaded` -/

theorem fileBytes_getD (off n i : Nat) (h : i < n) :
    (fileBytes off n).getD i 0#8 = scriptElfAt (off + i) := by
  unfold fileBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem length_fileBytes (off n : Nat) : (fileBytes off n).length = n := by
  unfold fileBytes; rw [List.length_map, List.length_range]

theorem imageLoaded_loaded {i : ProcessInputs} (hb : Bnds i) : ImageLoaded (loaded i) := by
  refine ⟨fun r hr hfr j hj => ?_, fun j hj => ?_⟩
  · show (loadMem i).perm _ = _ ∧ (loadMem i).metaReadable _ = _ ∧ (loadMem i).read8 _ = _
    rw [segs] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with c | c | c | c <;> subst c
    · simp only [sg, length_fileBytes] at hj ⊢
      rw [add_A]
      obtain ⟨p, mr, rd⟩ := load_ro hb (0x1000000 + j) (by omega) (by omega)
      refine ⟨p, mr, ?_⟩
      rw [rd, fileBytes_getD _ _ _ hj, show 0x1000000 + j - 0x1000000 = 0x0 + j by omega]
    · simp only [sg, length_fileBytes] at hj ⊢
      rw [add_A]
      obtain ⟨p, mr, rd⟩ := load_code hb (0x1001000 + j) (by omega) (by omega)
      refine ⟨p, mr, ?_⟩
      rw [rd, fileBytes_getD _ _ _ hj, show 0x1001000 + j - 0x1001000 = 0x0 + j by omega]
    · exact absurd (show ({ r := true, w := true, x := false } : Perm).frozen = true from hfr)
        (by decide)
    · exact absurd (show ({ r := true, w := true, x := false } : Perm).frozen = true from hfr)
        (by decide)
  · show (loadMem i).perm _ = _ ∧ (loadMem i).metaReadable _ = _ ∧ (loadMem i).read8 _ = _
    have hj' : j < 0x68 := hj
    have e : gotAddr + BitVec.ofNat 64 j = A (0x100fe10 + j) := add_A 0x100fe10 j
    rw [e]
    obtain ⟨p, rd⟩ := load_data hb (0x100fe10 + j) (by omega) (by omega)
    refine ⟨p.1, p.2, ?_⟩
    rw [rd]
    unfold dataB
    rw [if_pos (by omega), if_pos (by omega)]
    have hl : gotOff + j < scriptElfLen := by
      have : gotOff + 0x68 ≤ scriptElfLen := by decide
      omega
    unfold scriptElf
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl, Option.map_some,
      Option.getD_some]
    refine congrArg scriptElfAt ?_
    have g : gotOff = 0xde10 := rfl
    omega

/-! ## The `auxv` values -/

theorem auxF_values {i : ProcessInputs} (h : ctPre i) (F : Nat → Nat)
    (hF : auxF (fun _ => 0) (auxPairs i) = F) :
    F 3 = 0x1000040 ∧ F 4 = 56 ∧ F 5 = 8 ∧ F 6 = 4096 ∧ F 11 = F 12 ∧ F 13 = F 14 ∧ F 23 = 0 := by
  obtain ⟨⟨_, ⟨haux, _⟩, _⟩, _⟩ := h
  have ex : ∀ j ∈ [3, 4, 5, 6, 11, 12, 13, 14, 23],
      ∀ p ∈ i.init.auxv.extra.map (fun p => (p.1.toNat, p.2.toNat)), p.1 ≠ j := by
    intro j hj p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have f := (haux.extra_fresh.2 q hq).1
    intro e
    have : q.1 = BitVec.ofNat 64 j := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      · exact e
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        omega
    rw [this] at f
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with c | c | c | c | c | c | c | c | c <;> subst c <;> exact f (by decide)
  subst hF
  unfold auxPairs
  simp only [auxF_append]
  rw [auxF_notMem _ _ 3 (ex 3 (by decide)), auxF_notMem _ _ 4 (ex 4 (by decide)),
    auxF_notMem _ _ 5 (ex 5 (by decide)), auxF_notMem _ _ 6 (ex 6 (by decide)),
    auxF_notMem _ _ 11 (ex 11 (by decide)), auxF_notMem _ _ 12 (ex 12 (by decide)),
    auxF_notMem _ _ 13 (ex 13 (by decide)), auxF_notMem _ _ 14 (ex 14 (by decide)),
    auxF_notMem _ _ 23 (ex 23 (by decide))]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · show i.init.auxv.uid.toNat = i.init.auxv.euid.toNat
    rw [haux.no_setugid.1]
  · show i.init.auxv.gid.toNat = i.init.auxv.egid.toNat
    rw [haux.no_setugid.2]
  · show i.init.auxv.secure.toNat = 0
    rw [haux.nonsecure]; rfl

/-! ## `MainEntry_v2` -/

section

variable {i : ProcessInputs} {m : Memory}

theorem envOk {t : St} (h : FinalState i t) : EnvOk t := by
  have e := h.env
  refine ⟨by rw [h.tp]; rfl, fun a ha => ?_, fun a ha => ?_⟩
  · rcases ha with r | r
    · exact e.rwR (b := 0x100fe10) (n := 0x1f0) (by omega) (by omega) r
    · exact e.rwR (b := 0x1010e78) (n := 0xfb0) (by omega) (by omega) r
  · obtain ⟨ea, c1, c2⟩ := inRange_A (b := 0x1011e20) (n := 8) (by omega) ha
    rw [← ea]
    exact e.zero _ (by omega) (by omega) (e.unt _ (by omega) (by omega))

theorem heapInit (hp : ctPre i) {t : St} (h : FinalState i t) : HeapInit t := by
  have e := h.env
  have hb := e.hb
  obtain ⟨_, l2, l3, l4, l5, _, _, _, _, _, _, l12, l13⟩ := layout hb
  have sb := e.sp_bs
  have eR : (rawW i).length = (headW i).length + (auxW i).length := by
    unfold rawW; rw [List.length_append]
  have eH := length_headW i
  have eA := length_auxW i
  have eP := length_auxPairs (i := i)
  have byte0 : ∀ a, 0x1010f78 ≤ a → a < 0x1012000 → Unt2 (bs i) a → t.mem.read8 (A a) = 0#8 :=
    e.zero
  refine ⟨h.running, envOk h, fun a ha => ?_, ?_, ?_, ?_, fun a ha => ?_,
    ?_, ?_⟩
  · have key : ∀ b n, 0x1011000 ≤ b → b + n ≤ 0x1012000 → (b + n ≤ 0x1011008 ∨ 0x1011218 ≤ b) →
        InRange (A b) n a → IsRw t.mem a ∧ t.mem.read8 a = 0#8 := by
      intro b n h1 h2 h3 r
      refine ⟨e.rwR (by omega) h2 r, ?_⟩
      obtain ⟨ea, c1, c2⟩ := inRange_A (by omega) r
      rw [← ea]
      exact byte0 _ (by omega) (by omega) (e.unt _ (by omega) (by omega))
    rcases ha with r | r | r
    · exact key 0x1011218 0x3a0 (by omega) (by omega) (by omega) r
    · exact key 0x1011000 4 (by omega) (by omega) (by omega) r
    · exact key 0x1011004 4 (by omega) (by omega) (by omega) r
  · show t.mem.read8 (A 0x1010f7b) = 0#8
    exact byte0 _ (by omega) (by omega) (e.unt _ (by omega) (by omega))
  · show readLe t.mem (A 0x1010fa8) 8 = 4096
    rw [readLe8, e.final.page]; rfl
  · have eav : (A (sp0 i + 8 * (headW i).length)).toNat = sp0 i + 8 * (headW i).length :=
      A_toNat _ (by omega)
    refine ⟨A (sp0 i + 8 * (headW i).length), auxPairs i, ?_, ?_, fun j hj => ?_, ?_,
      fun j hj => ?_, ⟨infoB i, ?_⟩, fun rnd hr => ?_⟩
    · show readLe t.mem (A 0x1010f80) 8 = _
      rw [readLe8, e.final.auxv]
    · rw [eav, List.length_append, List.length_singleton]; omega
    · have b := auxPairs_bounds hp _ (List.getElem_mem hj)
      obtain ⟨g1, g2⟩ := aux_get j hj
      refine ⟨?_, ?_, b.1⟩
      · rw [add_A, e.word _ ((headW i).length + 2 * j) ((auxPairs i)[j]).1 (by omega)
          (raw_aux _ _ g1), A_toNat _ b.2.1]
      · rw [add_A, e.word _ ((headW i).length + (2 * j + 1)) ((auxPairs i)[j]).2 (by omega)
          (raw_aux _ _ g2), A_toNat _ b.2.2.1]
    · rw [add_A, e.word _ ((headW i).length + 2 * (auxPairs i).length) 0 (by omega)
        (raw_aux _ _ aux_end)]
      rfl
    · rw [add_A]
      exact Env.readable (e.rwS _ (by omega) (by omega))
    · unfold auxPairs
      refine List.mem_append_left _ ?_
      simp
    · have b := auxPairs_bounds hp _ hr
      have er : rnd = infoB i := b.2.2.2 rfl
      refine ⟨by omega, fun j hj => ?_⟩
      show IsReadable t.mem (A (rnd + j))
      exact Env.readable (e.rwS _ (by omega) (by omega))
  · have r : InRange (A 0x1000000) 0x12000 a := ha
    obtain ⟨ea, c1, c2⟩ := inRange_A (by omega) r
    rw [e.final.ok.1, ← ea]
    by_cases c : a.toNat < 0x1001000
    · rw [(load_ro hb _ c1 c).1]; rfl
    by_cases c' : a.toNat < 0x100f000
    · rw [(load_code hb _ (by omega) c').1]; rfl
    rw [(load_data hb _ (by omega) (by omega)).1.1]; rfl
  · rw [h.os]; rfl
  · rw [h.os]
    show 0x1012000 ≤ scriptImg.brkStart.toNat
    decide +kernel

theorem errStatic_cases {t : St} (_h : FinalState i t) (a : BitVec 64) (ha : ErrStatic a) :
    A a.toNat = a ∧ ((0x1011020 ≤ a.toNat ∧ a.toNat < 0x1011080) ∨
      (0x10115e0 ≤ a.toNat ∧ a.toNat < 0x1011e20) ∨ (0x10110f8 ≤ a.toNat ∧ a.toNat < 0x1011100) ∨
      a.toNat = 0x10110ba) := by
  refine ⟨ofNat_toNat a, ?_⟩
  unfold ErrStatic InRange at ha
  have e1 : bsslThreadLocalAddr.toNat = 0x1011020 := rfl
  have e2 : muslTsdAddr.toNat = 0x10115e0 := rfl
  have e3 : tdTsdAddr.toNat = 0x10110f8 := rfl
  have e4 : tdTsdUsedAddr.toNat = 0x10110ba := rfl
  omega

end

end Q770
end

section
-- module Solutions.Q854S.Q770.Start16
/-!
# Startup (q770): the layout and `singleStart`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

section

variable {i : ProcessInputs} {t : St}

/-! ## Each region as an interval of addresses -/

theorem drv_iv {a : BitVec 64} (r : DrvGlobals a) : 0x1011008 ≤ a.toNat ∧ a.toNat < 0x1011020 := by
  have r' : InRange (A 0x1011008) 24 a := r
  obtain ⟨_, c1, c2⟩ := inRange_A (by omega) r'
  omega

theorem hook_iv {a : BitVec 64} (r : OsslHookBytes a) :
    0x100fe30 ≤ a.toNat ∧ a.toNat < 0x100fe40 := by
  have r' : InRange (A 0x100fe30) 16 a := r
  obtain ⟨_, c1, c2⟩ := inRange_A (by omega) r'
  omega

theorem exit_iv {a : BitVec 64} (r : ExitStatics a) :
    (0x100fe68 ≤ a.toNat ∧ a.toNat < 0x100fe78) ∨ (0x10115b8 ≤ a.toNat ∧ a.toNat < 0x10115d4) ∨
    (0x1010e78 ≤ a.toNat ∧ a.toNat < 0x1010f68) := by
  unfold ExitStatics InRange at r
  have e1 : finiBoundsAddr.toNat = 0x100fe68 := rfl
  have e2 : oflHeadAddr.toNat = 0x10115c8 := rfl
  have e3 : oflLockAddr.toNat = 0x10115d0 := rfl
  have e4 : stdinUsedAddr.toNat = 0x10115c0 := rfl
  have e5 : stdoutUsedAddr.toNat = 0x10115b8 := rfl
  have e6 : stderrUsedAddr.toNat = 0x1010f60 := rfl
  have e7 : stderrFileAddr.toNat = 0x1010e78 := rfl
  omega

theorem err_iv (h : FinalState i t) {a : BitVec 64} (r : ErrStatic a) :
    (0x1011020 ≤ a.toNat ∧ a.toNat < 0x1011080) ∨
    (0x10115e0 ≤ a.toNat ∧ a.toNat < 0x1011e20) ∨ (0x10110f8 ≤ a.toNat ∧ a.toNat < 0x1011100) ∨
    a.toNat = 0x10110ba := (errStatic_cases h a r).2

theorem sp_toNat (h : FinalState i t) : t.sp.toNat = sp0 i - 48 := by
  obtain ⟨_, _, l3, l4, l5, _⟩ := layout h.env.hb
  rw [h.sp, A_toNat _ (by omega)]

theorem stack_iv (h : FinalState i t) {a : BitVec 64} (r : MainStack t a) :
    sp0 i - 48 - 2 ^ 20 ≤ a.toNat ∧ a.toNat < sp0 i - 48 := by
  have sb := h.env.sp_bs
  have es := sp_toNat h
  obtain ⟨c1, c2⟩ := r
  have : (t.sp - BitVec.ofNat 64 driverStackNeed).toNat = sp0 i - 48 - 2 ^ 20 := by
    have d : (BitVec.ofNat 64 driverStackNeed).toNat = 2 ^ 20 := rfl
    rw [BitVec.toNat_sub_of_le, es, d]
    rw [BitVec.le_def, es, d]; omega
  omega

theorem x1_word (h : FinalState i t) (j : Nat) (hj : j < i.argv.length) :
    readLe t.mem (t.regs.read 1 + BitVec.ofNat 64 (8 * j)) 8 = argP i j := by
  obtain ⟨_, _, l3, l4, l5, _⟩ := layout h.env.hb
  have b := argP_bounds h.env.hb j hj
  rw [h.x1, add_A, h.env.word _ (j + 1) (argP i j) (by omega) (raw_head _ _ (head_argv j hj)),
    A_toNat _ (by omega)]

theorem argvMem_iv (h : FinalState i t) {a : BitVec 64} (r : MainArgvMem t i.argv a) :
    (sp0 i + 8 ≤ a.toNat ∧ a.toNat < sp0 i + 8 + 8 * (i.argv.length + 1)) ∨
    (argvB i ≤ a.toNat ∧ a.toNat < top i) := by
  obtain ⟨_, _, l3, l4, l5, _⟩ := layout h.env.hb
  rcases r with r | ⟨j, hj, r⟩
  · rw [h.x1] at r
    obtain ⟨_, c1, c2⟩ := inRange_A (by omega) r
    exact Or.inl ⟨c1, c2⟩
  · have b := argP_bounds h.env.hb j hj
    have ed : i.argv.getD j [] = i.argv[j] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    have pl := (cstr_prefix (i.argv[j])).1
    rw [x1_word h j hj, ed] at r
    change InRange (A (argP i j)) _ a at r
    obtain ⟨_, c1, c2⟩ := inRange_A (by omega) r
    have : argvB i ≤ argP i j := Nat.le_add_right _ _
    exact Or.inr ⟨by omega, by omega⟩

/-! ## Layout -/

theorem others_iv (h : FinalState i t) {a : BitVec 64} (r : Others i t a) :
    (sp0 i - 48 - 2 ^ 20 ≤ a.toNat ∧ a.toNat < sp0 i + 8 * (headW i).length) ∨
    (argvB i ≤ a.toNat ∧ a.toNat < top i) := by
  have eH := length_headW i
  rcases r with r | r
  · have := stack_iv h r; omega
  · have := argvMem_iv h r; omega

theorem others_off (h : FinalState i t) (a : BitVec 64) (r : Others i t a) : ¬ InImage a := by
  have c := others_iv h r
  have sb := h.env.sp_bs
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := layout h.env.hb
  unfold InImage InRange
  intro q
  have e : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  omega

theorem auxv_len (hp : ctPre i) (h : FinalState i t) (k : Nat)
    (hk : ∀ j < k, readLe t.mem (A (sp0 i + 8 * (headW i).length) + BitVec.ofNat 64 (16 * j)) 8
      ≠ 0) : k ≤ (auxPairs i).length := by
  have hb := h.env.hb
  obtain ⟨_, _, l3, l4, l5, _, _, _, _, _, _, l12, l13⟩ := layout hb
  have eR : (rawW i).length = (headW i).length + (auxW i).length := by
    unfold rawW; rw [List.length_append]
  have eH := length_headW i
  have eA := length_auxW i
  have eP := length_auxPairs (i := i)
  rcases Nat.lt_or_ge (auxPairs i).length k with c | c
  · refine absurd ?_ (hk _ c)
    rw [add_A, h.env.word _ ((headW i).length + 2 * (auxPairs i).length) 0 (by omega)
      (raw_aux _ _ aux_end)]
    rfl
  · exact c

theorem mainLayout (hp : ctPre i) (h : FinalState i t) : MainLayout_v2 i.argv t := by
  have hb := h.env.hb
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := layout hb
  have eR : (rawW i).length = (headW i).length + (auxW i).length := by
    unfold rawW; rw [List.length_append]
  have eH := length_headW i
  have eA := length_auxW i
  have eP := length_auxPairs (i := i)
  have sb := h.env.sp_bs
  refine ⟨⟨Others i t, others_off h⟩, ⟨⟨fun a r => ?_, fun auxv k rnd hav htags => ?_⟩,
    fun auxv k rnd hav htags => ?_⟩, fun a r => r, fun a p q => ?_⟩
  · have c := others_iv h r
    have e : A a.toNat = a := ofNat_toNat a
    have rw : IsRw t.mem (A a.toNat) := by
      by_cases d : a.toNat < 0x1012000
      · exact h.env.rwD _ (by omega) d
      · exact h.env.rw (load_stack hb _ (by omega) (by omega)).1
    rw [e] at rw
    rw [rw.1]; rfl
  · have eauxv : auxv = A (sp0 i + 8 * (headW i).length) := by
      have : readLe t.mem (A 0x1010f80) 8 = auxv.toNat := hav
      rw [readLe8, h.env.final.auxv] at this
      exact (BitVec.eq_of_toNat_eq this).symm
    subst eauxv
    have hk := auxv_len hp h k htags
    refine ⟨fun a r o => ?_, fun h25 hv a r o => ?_⟩
    · have c := others_iv h o
      obtain ⟨_, c1, c2⟩ := inRange_A (by omega) r
      have d : a.toNat < sp0 i + 8 * (headW i).length → False := by omega
      omega
    · have hk' : k < (auxPairs i).length := by
        rcases Nat.lt_or_ge k (auxPairs i).length with c | c
        · exact c
        · have ek : k = (auxPairs i).length := by omega
          subst ek
          rw [add_A, h.env.word _ ((headW i).length + 2 * (auxPairs i).length) 0 (by omega)
            (raw_aux _ _ aux_end)] at h25
          exact absurd h25 (by decide)
      have b := auxPairs_bounds hp _ (List.getElem_mem hk')
      obtain ⟨g1, g2⟩ := aux_get k hk'
      rw [add_A, h.env.word _ ((headW i).length + 2 * k) ((auxPairs i)[k]).1 (by omega)
        (raw_aux _ _ g1), A_toNat _ b.2.1] at h25
      rw [add_A, h.env.word _ ((headW i).length + (2 * k + 1)) ((auxPairs i)[k]).2 (by omega)
        (raw_aux _ _ g2), A_toNat _ b.2.2.1] at hv
      have er : rnd = infoB i := hv ▸ b.2.2.2 h25
      subst er
      change InRange (A (infoB i)) 16 a at r
      obtain ⟨_, c1, c2⟩ := inRange_A (by omega) r
      have n : ¬ MainStack t a ∧ ¬ MainArgvMem t i.argv a := by
        refine ⟨fun s => ?_, fun s => ?_⟩
        · have := stack_iv h s; omega
        · have := argvMem_iv h s; omega
      rcases o with s | s
      · exact n.1 s
      · exact n.2 s
  · -- `HeapEnvOk_v2`: the auxv entries up to `AT_NULL` and the `AT_RANDOM` seed are off the image
    have eauxv : auxv = A (sp0 i + 8 * (headW i).length) := by
      have : readLe t.mem (A 0x1010f80) 8 = auxv.toNat := hav
      rw [readLe8, h.env.final.auxv] at this
      exact (BitVec.eq_of_toNat_eq this).symm
    subst eauxv
    have hk := auxv_len hp h k htags
    have e0 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
    refine ⟨fun a r => ?_, fun h25 hv a r => ?_⟩
    · obtain ⟨_, c1, c2⟩ := inRange_A (by omega) r
      unfold InImage InRange
      intro q
      omega
    · have hk' : k < (auxPairs i).length := by
        rcases Nat.lt_or_ge k (auxPairs i).length with c | c
        · exact c
        · have ek : k = (auxPairs i).length := by omega
          subst ek
          rw [add_A, h.env.word _ ((headW i).length + 2 * (auxPairs i).length) 0 (by omega)
            (raw_aux _ _ aux_end)] at h25
          exact absurd h25 (by decide)
      have b := auxPairs_bounds hp _ (List.getElem_mem hk')
      obtain ⟨g1, g2⟩ := aux_get k hk'
      rw [add_A, h.env.word _ ((headW i).length + 2 * k) ((auxPairs i)[k]).1 (by omega)
        (raw_aux _ _ g1), A_toNat _ b.2.1] at h25
      rw [add_A, h.env.word _ ((headW i).length + (2 * k + 1)) ((auxPairs i)[k]).2 (by omega)
        (raw_aux _ _ g2), A_toNat _ b.2.2.1] at hv
      have er : rnd = infoB i := hv ▸ b.2.2.2 h25
      subst er
      change InRange (A (infoB i)) 16 a at r
      obtain ⟨_, c1, c2⟩ := inRange_A (by omega) r
      unfold InImage InRange
      intro q
      omega
  · have x := stack_iv h p
    have y := argvMem_iv h q
    have eH := length_headW i
    omega

/-! ## `MainEntry_v2` -/

theorem errInit (h : FinalState i t) : ErrInit t := by
  have e := h.env
  refine ⟨envOk h, fun a ha hn => ?_, Or.inl ?_⟩
  · have c := err_iv h ha
    have n : ¬ (0x10110f8 ≤ a.toNat ∧ a.toNat < 0x1011100) := by
      intro q
      refine hn ?_
      show InRange (A 0x10110f8) 8 a
      unfold InRange
      rw [A_toNat _ (by omega)]
      omega
    rw [← ofNat_toNat a]
    exact e.zero _ (by omega) (by omega) (e.unt _ (by omega) (by omega))
  · show readLe t.mem (A 0x10110f8) 8 = 0
    exact readLe_zero _ _ _ (fun k hk =>
      e.zero _ (by omega) (by omega) (e.unt _ (by omega) (by omega)))

theorem exitView (h : FinalState i t) : ExitView t := by
  have e := h.env
  have dat : ∀ (n a : Nat), 0x100f000 ≤ a → a + n ≤ 0x1012000 →
      (a + n ≤ 0x1010f68 ∨ (0x1011218 ≤ a)) → readLe t.mem (A a) n = datV n a :=
    fun n a h1 h2 h3 => e.dat n a h1 h2 (fun k hk => e.unt _ (by omega) (by omega))
  refine ⟨fun a ha => ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have c : 0x100f000 ≤ a.toNat ∧ a.toNat < 0x1012000 := by
      rcases ha with r | r
      · have := exit_iv r; omega
      · have r' : InRange (A 0x1010f7b) 1 a := r
        obtain ⟨_, c1, c2⟩ := inRange_A (by omega) r'
        omega
    rw [← ofNat_toNat a]
    exact Env.readable (e.rwD _ c.1 c.2)
  · exact e.rwR (b := 0x10115d0) (n := 4) (by omega) (by omega) ha
  · show readLe t.mem (A 0x100fe68) 8 = readLe t.mem (A 0x100fe70) 8
    rw [dat 8 0x100fe68 (by omega) (by omega) (by omega),
      dat 8 0x100fe70 (by omega) (by omega) (by omega)]
    decide +kernel
  · show readLe t.mem (A 0x10115c8) 8 = 0
    rw [dat 8 0x10115c8 (by omega) (by omega) (by omega)]; decide +kernel
  · show readLe t.mem (A 0x10115d0) 4 = 0
    rw [dat 4 0x10115d0 (by omega) (by omega) (by omega)]; decide +kernel
  · show t.mem.read8 (A 0x1010f7b) = 0#8
    exact e.zero _ (by omega) (by omega) (e.unt _ (by omega) (by omega))
  · show readLe t.mem (A 0x10115c0) 8 = 0
    rw [dat 8 0x10115c0 (by omega) (by omega) (by omega)]; decide +kernel
  · show readLe t.mem (A 0x10115b8) 8 = 0
    rw [dat 8 0x10115b8 (by omega) (by omega) (by omega)]; decide +kernel
  · show readLe t.mem (A 0x1010f60) 8 = 0x1010e78
    rw [dat 8 0x1010f60 (by omega) (by omega) (by omega)]; decide +kernel
  · show 2 ^ 31 ≤ readLe t.mem (A 0x1010f04) 4
    rw [dat 4 0x1010f04 (by omega) (by omega) (by omega)]; decide +kernel
  · show readLe t.mem (A 0x1010e80) 8 = readLe t.mem (A 0x1010e88) 8
    rw [dat 8 0x1010e80 (by omega) (by omega) (by omega),
      dat 8 0x1010e88 (by omega) (by omega) (by omega)]
    decide +kernel
  · show readLe t.mem (A 0x1010ea0) 8 = readLe t.mem (A 0x1010eb0) 8
    rw [dat 8 0x1010ea0 (by omega) (by omega) (by omega),
      dat 8 0x1010eb0 (by omega) (by omega) (by omega)]
    decide +kernel

theorem mainEntry (hp : ctPre i) (h : FinalState i t) : MainEntry_v2 (ctPub i) (loaded i) t := by
  have e := h.env
  have hb := e.hb
  obtain ⟨l1, l2, l3, l4, l5, l6, _⟩ := layout hb
  have sb := e.sp_bs
  have es := sp_toNat h
  have zD : ∀ k < 24, dataB (0x1011008 + k) = 0#8 := fun k _ => data_zero _ (by omega)
  have zH : ∀ k < 16, dataB (0x100fe30 + k) = 0#8 := by decide +kernel
  have lo : (t.sp - BitVec.ofNat 64 driverStackNeed).toNat = sp0 i - 48 - 2 ^ 20 := by
    have d : (BitVec.ofNat 64 driverStackNeed).toNat = 2 ^ 20 := rfl
    rw [BitVec.toNat_sub_of_le, es, d]
    rw [BitVec.le_def, es, d]; omega
  refine ⟨h.running, h.pc, h.x30, envOk h, heapInit hp h, errInit h, exitView h, fun a r => ?_,
    fun a r => ?_, h.x0, mainArgv e t rfl h.x1 h.sp, mainLayout hp h, ?_, ?_, ?_, ?_, ?_, h.excl,
    ?_, by omega, ?_, by omega, ⟨by rw [lo, es]; unfold driverStackNeed; omega, by omega,
      fun a r => ?_⟩⟩
  · have c := hook_iv r
    rw [← ofNat_toNat a]
    refine ⟨Env.readable (e.rwD _ (by omega) (by omega)), ?_⟩
    rw [e.byte _ (by omega) (by omega) (e.unt _ (by omega) (by omega)),
      show a.toNat = 0x100fe30 + (a.toNat - 0x100fe30) by omega]
    exact zH _ (by omega)
  · have c := drv_iv r
    rw [← ofNat_toNat a]
    exact ⟨e.rwD _ (by omega) (by omega),
      e.zero _ (by omega) (by omega) (e.unt _ (by omega) (by omega))⟩
  · unfold StdinAt; rw [h.os]; exact ⟨_, rfl, rfl, rfl, rfl⟩
  · unfold StdoutOk; rw [h.os]; exact ⟨_, rfl, rfl, rfl⟩
  · rw [h.os]
  · rw [h.os]; rfl
  · show t.os.physMemAvail = (loaded i).os.physMemAvail
    rw [h.os]
  · refine ⟨[(0x1000000, 0x12000), (botS i, i.init.stackSize)], by show 2 ≤ 8; omega, ?_, fun a _ hm => ?_⟩
    · show 0x12000 + (i.init.stackSize + 0) ≤ 2 ^ 20 + i.init.stackSize
      omega
    · rw [e.final.ok.1] at hm
      have hsz := hb.sizeLe
      have eb : botS i = top i - i.init.stackSize := rfl
      rcases load_mapped hb a hm with c | c
      · exact ⟨_, List.mem_cons_self, c.1, c.2⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, c.1, by dsimp only; omega⟩
  · show 2 ^ 20 ≤ t.sp.toNat
    omega
  · have c : MainStack t a := r
    have iv := stack_iv h c
    refine ⟨?_, ?_⟩
    · rw [← ofNat_toNat a]
      exact e.rw (load_stack hb _ (by omega) (by omega)).1
    · exact others_off h a (Or.inl c)

end

/-! ## `singleStart` -/

theorem single (k : St → St) (hk : KernelOk k) : SingleStart k := by
  intro i s hp hs
  have hb := bnds i hp
  rw [loadState_eq i s hp hs]
  have hp' := hp
  obtain ⟨⟨hargs, _⟩, _, hne, _⟩ := hp'
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := layout hb
  have hargc : 0 < i.argv.length := List.length_pos_iff.2 hne
  have eR : (rawW i).length = (headW i).length + (auxW i).length := by
    unfold rawW; rw [List.length_append]
  have eH := length_headW i
  have eA := length_auxW i
  have eP := length_auxPairs (i := i)
  have hsz := hb.size
  have hsl := hb.sizeLe
  have hu : upperRaw i = 8 + strLen i.argv + strLen i.envp + (i.execfn.length + 1) + 8 := rfl
  have ebot : botS i = top i - i.init.stackSize := rfl
  have hlen := length_le_strLen i.argv
  have hn : i.argv.length < 2 ^ 31 := by omega
  have ebs : bs i = sp0 i - 4096 := rfl
  have b0 := argP_bounds hb 0 hargc
  have a0 : argP i 0 = argvB i := by
    show argvB i + strLen (i.argv.take 0) = argvB i
    rfl
  obtain ⟨F, hF⟩ : ∃ F, auxF (fun _ => 0) (auxPairs i) = F := ⟨_, rfl⟩
  obtain ⟨f3, f4, f5, f6, f12, f14, f23⟩ := auxF_values hp F hF
  have ev_bound : ∀ j, j < i.envp.length →
      strAddr (envpB i) i.envp j ≠ 0 ∧ strAddr (envpB i) i.envp j < 2 ^ 64 := by
    intro j hj
    have := strLen_get i.envp j hj
    have q : strAddr (envpB i) i.envp j = envpB i + strLen (i.envp.take j) := rfl
    omega
  have run := startup_q854s (k := k) hk (e := loaded i)
    (Q := fun t => t.os = (loaded i).os ∧ Stop t ∧ ImageLoaded t ∧ MainEntry_v2 (ctPub i) (loaded i) t)
    rfl rfl (base hb) (loadedOK hb) (sp0 i) i.argv.length (argP i 0) i.envp.length
    (i.argv[0]).length (by omega) l6 hn
    (stkW hb _ 0 _ (by omega) (raw_head _ _ head_argc))
    (stkW hb _ 1 _ (by omega) (raw_head _ _ (head_argv 0 hargc)))
    (fun j => strAddr (envpB i) i.envp j)
    (fun j hj => ⟨stkW hb _ (i.argv.length + 2 + j) _ (by omega) (raw_head _ _ (head_envp j hj)),
      ev_bound j hj⟩)
    (stkW hb _ (i.argv.length + 2 + i.envp.length) _ (by omega) (raw_head _ _ head_envp_end))
    (auxPairs i) (sp0 i + 8 * (headW i).length) (by omega) (by omega)
    (fun t ht => by
      have b := auxPairs_bounds hp _ (List.getElem_mem ht)
      obtain ⟨g1, g2⟩ := aux_get t ht
      exact ⟨stkW hb _ ((headW i).length + 2 * t) _ (by omega) (raw_aux _ _ g1),
        stkW hb _ ((headW i).length + (2 * t + 1)) _ (by omega) (raw_aux _ _ g2), b.1, b.2.1⟩)
    (stkW hb _ ((headW i).length + 2 * (auxPairs i).length) _ (by omega) (raw_aux _ _ aux_end))
    (by omega) (by omega)
    (by
      have b := argv_byte hb 0 (i.argv[0]).length hargc (Nat.le_refl _)
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at b
      exact Option.some.inj b)
    F hF f3 f4 f5 f6 f12 f14 f23
    (loaded i).regs.regs (loaded i).pstate
    (fun r' ps' m' fin h0 h1 h30 => by
      have env : Env i m' := ⟨hb, fin⟩
      have fs : FinalState i (mk { loaded i with tpidrEl0 := A 0x1011150 } r' (A (sp0 i - 48))
          (P 0x704) ps' m') :=
        ⟨rfl, rfl, rfl, rfl, h0, h1, h30, rfl, rfl, env⟩
      refine ⟨rfl, Or.inl ⟨rfl, rfl⟩, ?_, mainEntry hp fs⟩
      refine Inv.image (F := Q770.F (bs i)) fin.ok (fun a ha => ?_) (fun a ha g => ?_) rfl
        (imageLoaded_loaded hb)
      · exact (base hb).footRw a ha
      · have c : Foot (bs i) a.toNat := ha
        unfold Foot at c
        obtain ⟨x, y⟩ := g
        have e1 : gotAddr.toNat = 0x100fe10 := rfl
        have e2 : gotLen = 0x68 := rfl
        omega)
  have pc : scriptImg.entry = P 0x6c0 := by decide +kernel
  have es : mk (loaded i) (loaded i).regs.regs (A (sp0 i)) (P 0x6c0) (loaded i).pstate (loadMem i)
      = loaded i := by
    rw [← pc]; exact (self_mk (loaded i)).symm
  rw [es] at run
  obtain ⟨t, r, h1, h2, h3, h4⟩ := run
  exact ⟨t, r, h1, h2, h3, h4⟩

end Q770
end

section
-- module Solutions.Q854S.Q770.Start
/-!
# `StartOk_v2` (q770)

The startup of the driver binary, from `_start` to `main`, establishes `MainEntry_v2`.
The proof is in `Start1.lean` to `Start16.lean`; `Q770.startup` (Start12) is the symbolic
execution and `Q770.single` (Start16) the assembly of the postcondition.
-/

open Arm64 ChachaPolyCt

namespace Q770

theorem singleStart (k : St → St) (hk : KernelOk k) : SingleStart k := single k hk

theorem startOk : ∀ k, KernelOk k → StartOk_v2 (kernelProgram k) :=
  fun k hk => startOk_of_single k (singleStart k hk)

end Q770
end

section
-- module Solutions.Q854S.Q807.StartExit
open ChachaPolyCt

theorem ChachaPolyCt.startOk_and_exitOk_v2_dev :
    ∀ k, KernelOk k → StartOk_v2 (kernelProgram k) ∧ ExitOk (kernelProgram k) :=
  fun k hk => ⟨Q770.startOk k hk, Q770.exitOk k hk⟩
end

theorem solution : type_of% @ChachaPolyCt.startOk_and_exitOk_v2_dev := @ChachaPolyCt.startOk_and_exitOk_v2_dev
