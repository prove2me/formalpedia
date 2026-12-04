-- Prove2me | solution 1 for OpenProblems.QEDM032.thin_prod_offline_algorithm
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-03T17:56:00.902145+00:00
-- url     : https://prove2.me/submissions/17388357-c6dc-4600-8deb-95470f3e342a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction
import Definitions.hex_2d.hex_ce.Def_QED_M032_Linker
import Theorems.hex_01.hex_1a.Thm_OpenProblems_QEDM032_thin_prod_offline_algorithm_d1
import Theorems.hex_52.hex_15.Thm_OpenProblems_QEDM032_thin_prod_offline_algorithm_recursion

namespace OpenProblems.QEDM032

noncomputable section

lemma relocProg_length (off : ℕ) (prog : List WRInstr) :
    (relocProg off prog).length = prog.length := by
  simp [relocProg]

lemma relocProg_getElem? (off : ℕ) (prog : List WRInstr) (i : ℕ) :
    (relocProg off prog)[i]? = (prog[i]?).map (shiftIns off) := by
  simp [relocProg]

lemma relocProg_getElem?_some (off : ℕ) (prog : List WRInstr) {i : ℕ} {ins : WRInstr}
    (h : prog[i]? = some ins) :
    (relocProg off prog)[i]? = some (shiftIns off ins) := by
  rw [relocProg_getElem?, h]
  rfl

lemma shiftIns_jumpTarget (off : ℕ) (ins : WRInstr) (t : ℕ)
    (h : wrJumpTarget ins = some t) :
    wrJumpTarget (shiftIns off ins) = some (t + off) := by
  cases ins <;> simp_all [wrJumpTarget, shiftIns]

lemma shiftIns_eq_halt_iff (off : ℕ) (ins : WRInstr) :
    shiftIns off ins = .halt ↔ ins = .halt := by
  cases ins <;> simp [shiftIns]

/-- Run from an arbitrary configuration. -/
def RunsFrom (prog : List WRInstr) (w : ℕ) (s : WRCfg) (t : ℕ) (out : List ℕ) : Prop :=
  WRHalted prog ((wrStep prog w (fun _ => 0))^[t] s) ∧
    wrOutput ((wrStep prog w (fun _ => 0))^[t] s) = out

lemma runsWithin_iff_runsFrom {prog : List WRInstr} {w : ℕ} {input : List ℕ} {t : ℕ}
    {out : List ℕ} :
    RunsWithin prog w input t out ↔ RunsFrom prog w (wrInit w input) t out := Iff.rfl

/-- The `halt` instruction is at the last index of a well-formed program. -/
lemma wf_last (prog : List WRInstr) (hWF : WFProg prog) :
    prog[prog.length - 1]? = some .halt := by
  have h := hWF.2
  simpa [List.getLast?_eq_getElem?] using h

lemma wf_length_pos {prog : List WRInstr} (hWF : WFProg prog) : 0 < prog.length := by
  cases prog with
  | nil => simp [WFProg] at hWF
  | cons a l => simp

lemma getElem?_some_lt {prog : List WRInstr} {i : ℕ} {ins : WRInstr}
    (h : prog[i]? = some ins) : i < prog.length := by
  by_contra hge
  rw [List.getElem?_eq_none (by omega)] at h
  simp at h

/-- In a well-formed program, the successor of a non-`halt` instruction stays inside. -/
lemma wf_succ_lt (prog : List WRInstr) (hWF : WFProg prog) {i : ℕ} {ins : WRInstr}
    (hi : prog[i]? = some ins) (hne : ins ≠ .halt) :
    i + 1 < prog.length := by
  have hi' := getElem?_some_lt hi
  by_contra h
  have hlen : i + 1 = prog.length := by omega
  have hlast := wf_last prog hWF
  rw [← hlen] at hlast
  simp only [Nat.add_sub_cancel] at hlast
  rw [hi] at hlast
  simp only [Option.some.injEq] at hlast
  exact hne hlast

end
end OpenProblems.QEDM032

namespace OpenProblems.QEDM032

noncomputable section

lemma placed_getElem? (A B P : List WRInstr) (pre : ℕ) (hA : A.length = pre)
    {i : ℕ} (hi : i < P.length) {ins : WRInstr} (hins : P[i]? = some ins) :
    (A ++ (relocProg pre P ++ B))[pre + i]? = some (shiftIns pre ins) := by
  rw [List.getElem?_append_right (by simp only [hA]; omega)]
  rw [show pre + i - A.length = i by simp only [hA]; omega]
  rw [List.getElem?_append_left (by simp only [relocProg_length]; omega)]
  exact relocProg_getElem?_some pre P hins

lemma placed_step_nonhalt (A B P : List WRInstr) (pre w : ℕ) (hA : A.length = pre)
    (hWF : WFProg P) (s : WRCfg) (hpc : s.pc < P.length) {ins : WRInstr}
    (hins : P[s.pc]? = some ins) (hne : ins ≠ .halt) :
    wrStep (A ++ (relocProg pre P ++ B)) w (fun _ => 0) { s with pc := pre + s.pc }
      = { wrStep P w (fun _ => 0) s with pc := pre + (wrStep P w (fun _ => 0) s).pc } := by
  have hplaced := placed_getElem? A B P pre hA hpc hins
  obtain ⟨pc, reg, mem, rc⟩ := s
  simp only at hpc hins hplaced ⊢
  cases ins with
  | const d c => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | load d a => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | store a r => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | add d a b => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | sub d a b => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | mul d a b => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | div d a b => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | band d a b => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | bor d a b => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | bxor d a b => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | shl d a b => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | shr d a b => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | rand d => simp [wrStep, hins, hplaced, shiftIns] <;> omega
  | halt => exact absurd rfl hne
  | jmp t =>
    have ht : t < P.length := hWF.1 pc (.jmp t) t hins rfl
    simp only [wrStep, hins, hplaced, shiftIns]
    congr 1
    omega
  | jz a t =>
    have ht : t < P.length := hWF.1 pc (.jz a t) t hins rfl
    simp only [wrStep, hins, hplaced, shiftIns]
    split <;> simp <;> omega
  | jlt a b t =>
    have ht : t < P.length := hWF.1 pc (.jlt a b t) t hins rfl
    simp only [wrStep, hins, hplaced, shiftIns]
    split <;> simp <;> omega

lemma placed_step_halt (A B P : List WRInstr) (pre w : ℕ) (hA : A.length = pre)
    (s : WRCfg) (hpc : s.pc < P.length)
    (hins : P[s.pc]? = some .halt) :
    WRHalted (A ++ (relocProg pre P ++ B))
        (wrStep (A ++ (relocProg pre P ++ B)) w (fun _ => 0) { s with pc := pre + s.pc }) ∧
      (wrStep (A ++ (relocProg pre P ++ B)) w (fun _ => 0) { s with pc := pre + s.pc }).reg
        = (wrStep P w (fun _ => 0) s).reg ∧
      (wrStep (A ++ (relocProg pre P ++ B)) w (fun _ => 0) { s with pc := pre + s.pc }).mem
        = (wrStep P w (fun _ => 0) s).mem ∧
      (wrStep (A ++ (relocProg pre P ++ B)) w (fun _ => 0) { s with pc := pre + s.pc }).rc
        = (wrStep P w (fun _ => 0) s).rc := by
  have hplaced := placed_getElem? A B P pre hA hpc hins
  obtain ⟨pc, reg, mem, rc⟩ := s
  simp only at hpc hins hplaced ⊢
  simp only [wrStep, hins, hplaced, shiftIns]
  refine ⟨?_, trivial, trivial, trivial⟩
  unfold WRHalted
  simp

end
end OpenProblems.QEDM032

namespace OpenProblems.QEDM032

noncomputable section

lemma wf_step_pc_le (P : List WRInstr) (hWF : WFProg P) (w : ℕ) (s : WRCfg)
    (hs : s.pc ≤ P.length) :
    (wrStep P w (fun _ => 0) s).pc ≤ P.length := by
  by_cases hlt : s.pc < P.length
  · obtain ⟨ins, hins⟩ : ∃ ins, P[s.pc]? = some ins := by
      cases h : P[s.pc]? with
      | none =>
        exfalso
        have := List.getElem?_eq_none_iff.mp h
        omega
      | some ins => exact ⟨ins, rfl⟩
    cases ins with
    | const d c =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | load d a =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | store a r =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | add d a b =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | sub d a b =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | mul d a b =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | div d a b =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | band d a b =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | bor d a b =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | bxor d a b =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | shl d a b =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | shr d a b =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | rand d =>
      have := wf_succ_lt P hWF hins (by simp)
      simp [wrStep, hins]; omega
    | halt =>
      simp [wrStep, hins]
    | jmp t =>
      have ht : t < P.length := hWF.1 s.pc (.jmp t) t hins rfl
      simp [wrStep, hins]; omega
    | jz a t =>
      have ht : t < P.length := hWF.1 s.pc (.jz a t) t hins rfl
      have hs1 := wf_succ_lt P hWF hins (by simp : (WRInstr.jz a t) ≠ .halt)
      simp only [wrStep, hins]
      split <;> omega
    | jlt a b t =>
      have ht : t < P.length := hWF.1 s.pc (.jlt a b t) t hins rfl
      have hs1 := wf_succ_lt P hWF hins (by simp : (WRInstr.jlt a b t) ≠ .halt)
      simp only [wrStep, hins]
      split <;> omega
  · have hnone : P[s.pc]? = none := List.getElem?_eq_none (by omega)
    simp [wrStep, hnone]
    omega

lemma wf_iterate_pc_le (P : List WRInstr) (hWF : WFProg P) (w : ℕ) (s : WRCfg)
    (hs : s.pc ≤ P.length) (t : ℕ) :
    ((wrStep P w (fun _ => 0))^[t] s).pc ≤ P.length := by
  induction t generalizing s with
  | zero => simpa using hs
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (wf_step_pc_le P hWF w s hs)

end
end OpenProblems.QEDM032

namespace OpenProblems.QEDM032

noncomputable section

lemma wf_step_eq_length_iff (P : List WRInstr) (hWF : WFProg P) (w : ℕ) (s : WRCfg)
    {ins : WRInstr} (hins : P[s.pc]? = some ins) :
    (wrStep P w (fun _ => 0) s).pc = P.length ↔ ins = .halt := by
  constructor
  · intro h
    by_contra hne
    cases ins with
    | const d c =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | load d a =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | store a r =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | add d a b =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | sub d a b =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | mul d a b =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | div d a b =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | band d a b =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | bor d a b =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | bxor d a b =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | shl d a b =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | shr d a b =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | rand d =>
      have := wf_succ_lt P hWF hins hne
      simp [wrStep, hins] at h; omega
    | jmp t =>
      have ht : t < P.length := hWF.1 s.pc (.jmp t) t hins rfl
      simp [wrStep, hins] at h; omega
    | jz a t =>
      have ht : t < P.length := hWF.1 s.pc (.jz a t) t hins rfl
      have hs1 := wf_succ_lt P hWF hins hne
      simp only [wrStep, hins] at h
      split at h <;> omega
    | jlt a b t =>
      have ht : t < P.length := hWF.1 s.pc (.jlt a b t) t hins rfl
      have hs1 := wf_succ_lt P hWF hins hne
      simp only [wrStep, hins] at h
      split at h <;> omega
    | halt => exact absurd rfl hne
  · intro h
    subst h
    simp [wrStep, hins]

lemma wrStep_halted (prog : List WRInstr) (w : ℕ) (tape : ℕ → ℕ) (s : WRCfg)
    (hs : WRHalted prog s) : wrStep prog w tape s = s := by
  obtain ⟨pc, reg, mem, rc⟩ := s
  simp only [wrStep, WRHalted] at hs ⊢
  rw [List.getElem?_eq_none hs]

lemma iterate_halted {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg}
    (hs : WRHalted prog s) (t : ℕ) :
    (wrStep prog w tape)^[t] s = s := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, wrStep_halted _ _ _ _ hs]

end
end OpenProblems.QEDM032

namespace OpenProblems.QEDM032

noncomputable section

/-- Simulation invariant for a program placed after a prefix. -/
def SimInv (A B P : List WRInstr) (pre w t : ℕ) (s : WRCfg) : Prop :=
  let c := (wrStep P w (fun _ => 0))^[t] s
  let d := (wrStep (A ++ (relocProg pre P ++ B)) w (fun _ => 0))^[t] { s with pc := pre + s.pc }
  c.pc ≤ P.length ∧
    (c.pc < P.length → d = { c with pc := pre + c.pc }) ∧
    (c.pc = P.length →
      WRHalted (A ++ (relocProg pre P ++ B)) d ∧
        d.reg = c.reg ∧ d.mem = c.mem ∧ d.rc = c.rc)

lemma simInv_induction (A B P : List WRInstr) (pre w : ℕ) (hA : A.length = pre)
    (hWF : WFProg P) :
    ∀ (t : ℕ) (s : WRCfg), s.pc < P.length → SimInv A B P pre w t s := by
  intro t
  induction t with
  | zero =>
    intro s hs
    unfold SimInv
    dsimp only
    simp only [Function.iterate_zero_apply]
    refine ⟨by omega, ?_, ?_⟩
    · simp
    · intro h; omega
  | succ t ih =>
    intro s hs
    obtain ⟨ins, hins⟩ : ∃ ins, P[s.pc]? = some ins := by
      cases h : P[s.pc]? with
      | none =>
        exfalso
        have := List.getElem?_eq_none_iff.mp h
        omega
      | some ins => exact ⟨ins, rfl⟩
    by_cases hhalt : ins = .halt
    · subst hhalt
      have hc1 : (wrStep P w (fun _ => 0) s).pc = P.length := by
        simp [wrStep, hins]
      have hd1 := placed_step_halt A B P pre w hA s hs hins
      unfold SimInv
      dsimp only
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have hc1halt : WRHalted P (wrStep P w (fun _ => 0) s) := by
        unfold WRHalted; omega
      rw [iterate_halted hc1halt t, iterate_halted hd1.1 t]
      refine ⟨by omega, ?_, ?_⟩
      · intro h; omega
      · intro h
        exact ⟨hd1.1, hd1.2.1, hd1.2.2.1, hd1.2.2.2⟩
    · have hc1lt : (wrStep P w (fun _ => 0) s).pc < P.length := by
        have hle := wf_step_pc_le P hWF w s (by omega)
        have hne : (wrStep P w (fun _ => 0) s).pc ≠ P.length := by
          intro h
          exact hhalt ((wf_step_eq_length_iff P hWF w s hins).mp h)
        omega
      have hd1 := placed_step_nonhalt A B P pre w hA hWF s hs hins hhalt
      unfold SimInv
      dsimp only
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hd1]
      exact ih (wrStep P w (fun _ => 0) s) hc1lt

lemma runsFrom_place (A B P : List WRInstr) (pre w : ℕ) (hA : A.length = pre)
    (hWF : WFProg P) (s : WRCfg) (t : ℕ) (out : List ℕ)
    (hs : s.pc < P.length) (h : RunsFrom P w s t out) :
    RunsFrom (A ++ (relocProg pre P ++ B)) w { s with pc := pre + s.pc } t out := by
  obtain ⟨hhalt, hout⟩ := h
  have hsim := simInv_induction A B P pre w hA hWF t s hs
  unfold SimInv at hsim
  dsimp only at hsim
  obtain ⟨hle, hlt, heq⟩ := hsim
  have hcpc : ((wrStep P w (fun _ => 0))^[t] s).pc = P.length := by
    have := hhalt
    unfold WRHalted at this
    omega
  obtain ⟨hdhalt, hdreg, hdmem, hdrc⟩ := heq hcpc
  refine ⟨hdhalt, ?_⟩
  unfold wrOutput
  rw [hdreg, hdmem]
  exact hout

end
end OpenProblems.QEDM032

namespace OpenProblems.QEDM032

noncomputable section

/-- The seven-instruction dispatch prefix; the jump target `t` is the `D = 1` branch. -/
def dspPrefix (t : ℕ) : List WRInstr :=
  [ .const 3 1, .load 2 3, .const 3 1, .sub 2 2 3, .jz 2 t,
    .const 2 0, .const 3 0 ]

/-- The dispatcher program: reads `D` from `M[1]`, runs `P1` when `D = 1` and `P2` otherwise. -/
def dispatcher (P1 P2 : List WRInstr) : List WRInstr :=
  dspPrefix (7 + P2.length) ++
    (relocProg 7 P2 ++
      ([ .const 2 0, .const 3 0 ] ++ relocProg (9 + P2.length) P1))

lemma dspPrefix_length (t : ℕ) : (dspPrefix t).length = 7 := by
  simp [dspPrefix]

lemma dispatcher_length (P1 P2 : List WRInstr) :
    (dispatcher P1 P2).length = 9 + P2.length + P1.length := by
  simp [dispatcher, dspPrefix_length, relocProg_length]
  omega

lemma dspPrefix_getElem? (t i : ℕ) (hi : i < 7) :
    (dspPrefix t)[i]? = [ .const 3 1, .load 2 3, .const 3 1, .sub 2 2 3, .jz 2 t,
    .const 2 0, .const 3 0 ][i]? := by
  simp [dspPrefix]

end
end OpenProblems.QEDM032

namespace OpenProblems.QEDM032

noncomputable section



end
end OpenProblems.QEDM032

namespace OpenProblems.QEDM032

noncomputable section

lemma step_const {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc d v : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.const d v)) :
    wrStep prog w tape s = { s with pc := pc + 1, reg := Function.update s.reg d (v % 2 ^ w) } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]

lemma step_load {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc d a : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.load d a)) :
    wrStep prog w tape s = { s with pc := pc + 1, reg := Function.update s.reg d (s.mem (s.reg a) % 2 ^ w) } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]

lemma step_sub {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc d a b : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.sub d a b)) :
    wrStep prog w tape s = { s with pc := pc + 1, reg := Function.update s.reg d ((s.reg a - s.reg b) % 2 ^ w) } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]

lemma step_jz {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc a t : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.jz a t)) :
    wrStep prog w tape s = { s with pc := if s.reg a = 0 then t else pc + 1 } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]
  by_cases h0 : s.reg a = 0 <;> simp [h0]

@[simp] lemma dsp0 (t : ℕ) (rest : List WRInstr) :
    (dspPrefix t ++ rest)[0]? = some (.const 3 1) := by
  rw [List.getElem?_append_left (by simp [dspPrefix])]; rfl

@[simp] lemma dsp1 (t : ℕ) (rest : List WRInstr) :
    (dspPrefix t ++ rest)[1]? = some (.load 2 3) := by
  rw [List.getElem?_append_left (by simp [dspPrefix])]; rfl

@[simp] lemma dsp2 (t : ℕ) (rest : List WRInstr) :
    (dspPrefix t ++ rest)[2]? = some (.const 3 1) := by
  rw [List.getElem?_append_left (by simp [dspPrefix])]; rfl

@[simp] lemma dsp3 (t : ℕ) (rest : List WRInstr) :
    (dspPrefix t ++ rest)[3]? = some (.sub 2 2 3) := by
  rw [List.getElem?_append_left (by simp [dspPrefix])]; rfl

@[simp] lemma dsp4 (t : ℕ) (rest : List WRInstr) :
    (dspPrefix t ++ rest)[4]? = some (.jz 2 t) := by
  rw [List.getElem?_append_left (by simp [dspPrefix])]; rfl

@[simp] lemma dsp5 (t : ℕ) (rest : List WRInstr) :
    (dspPrefix t ++ rest)[5]? = some (.const 2 0) := by
  rw [List.getElem?_append_left (by simp [dspPrefix])]; rfl

@[simp] lemma dsp6 (t : ℕ) (rest : List WRInstr) :
    (dspPrefix t ++ rest)[6]? = some (.const 3 0) := by
  rw [List.getElem?_append_left (by simp [dspPrefix])]; rfl

lemma dspPrefix_run_D2 (t : ℕ) (rest : List WRInstr) (w : ℕ) (inp : List ℕ)
    (hw : 1 < 2 ^ w) (hD : 2 ≤ inp.getD 1 0) (hDlt : inp.getD 1 0 < 2 ^ w) :
    (wrStep (dspPrefix t ++ rest) w (fun _ => 0))^[7] (wrInit w inp)
      = { wrInit w inp with pc := 7 } := by
  let e0 : WRCfg := wrInit w inp
  let e1 : WRCfg := { e0 with pc := 1, reg := Function.update e0.reg 3 (1 % 2 ^ w) }
  have q1 : wrStep (dspPrefix t ++ rest) w (fun _ => 0) e0 = e1 :=
    step_const (s := e0) (pc := 0) rfl (dsp0 t rest)
  let e2 : WRCfg := { e1 with pc := 2, reg := Function.update e1.reg 2 (e1.mem (e1.reg 3) % 2 ^ w) }
  have q2 : wrStep (dspPrefix t ++ rest) w (fun _ => 0) e1 = e2 :=
    step_load (s := e1) (pc := 1) rfl (dsp1 t rest)
  let e3 : WRCfg := { e2 with pc := 3, reg := Function.update e2.reg 3 (1 % 2 ^ w) }
  have q3 : wrStep (dspPrefix t ++ rest) w (fun _ => 0) e2 = e3 :=
    step_const (s := e2) (pc := 2) rfl (dsp2 t rest)
  let e4 : WRCfg := { e3 with pc := 4, reg := Function.update e3.reg 2 ((e3.reg 2 - e3.reg 3) % 2 ^ w) }
  have q4 : wrStep (dspPrefix t ++ rest) w (fun _ => 0) e3 = e4 :=
    step_sub (s := e3) (pc := 3) rfl (dsp3 t rest)
  have hreg2 : e4.reg 2 = inp.getD 1 0 - 1 := by
    have h1 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt hw
    have hlt : inp.getD 1 0 - 1 < 2 ^ w := by omega
    have hDval : inp[1]?.getD 0 = inp.getD 1 0 := rfl
    simp only [e4, e3, e2, e1, e0, wrInit, Function.update_self,
      Function.update_of_ne (by decide : (2:ℕ) ≠ 3)]
    rw [h1, Nat.mod_eq_of_lt hDlt, Nat.mod_eq_of_lt hlt]
  have hreg3 : e4.reg 3 = 1 := by
    have h1 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt hw
    simp [e4, e3, e2, e1, e0, wrInit, Function.update, h1]
  have hne : e4.reg 2 ≠ 0 := by rw [hreg2]; omega
  let e5 : WRCfg := { e4 with pc := 5 }
  have q5 : wrStep (dspPrefix t ++ rest) w (fun _ => 0) e4 = e5 := by
    rw [step_jz (s := e4) (pc := 4) rfl (dsp4 t rest)]
    simp only [e5, if_neg hne]
  let e6 : WRCfg := { e5 with pc := 6, reg := Function.update e5.reg 2 (0 % 2 ^ w) }
  have q6 : wrStep (dspPrefix t ++ rest) w (fun _ => 0) e5 = e6 :=
    step_const (s := e5) (pc := 5) rfl (dsp5 t rest)
  let e7 : WRCfg := { e6 with pc := 7, reg := Function.update e6.reg 3 (0 % 2 ^ w) }
  have q7 : wrStep (dspPrefix t ++ rest) w (fun _ => 0) e6 = e7 :=
    step_const (s := e6) (pc := 6) rfl (dsp6 t rest)
  have hfin : (wrStep (dspPrefix t ++ rest) w (fun _ => 0))^[7] e0 = e7 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [q1, q2, q3, q4, q5, q6, q7]
  rw [hfin]
  simp only [e7, e6, e5, e4, e3, e2, e1, e0, wrInit]
  rw [WRCfg.mk.injEq]
  refine ⟨by simp, ?_, by simp, by simp⟩
  funext r
  by_cases h2 : r = 2
  · simp [Function.update, h2]
  · by_cases h3 : r = 3
    · simp [Function.update, h3]
    · simp [Function.update, h2, h3]

end
end OpenProblems.QEDM032

namespace OpenProblems.QEDM032

noncomputable section

lemma dsp_getElem?_rest (t k : ℕ) (rest : List WRInstr) (h : t = 7 + k) :
    (dspPrefix t ++ rest)[t]? = rest[k]? := by
  subst h
  rw [List.getElem?_append_right (by simp [dspPrefix])]
  rw [dspPrefix_length]
  simp

lemma dsp_getElem?_rest_succ (k : ℕ) (rest : List WRInstr) :
    (dspPrefix (7 + k) ++ rest)[7 + k + 1]? = rest[k + 1]? := by
  rw [List.getElem?_append_right (by rw [dspPrefix_length]; omega)]
  rw [dspPrefix_length]
  congr 1
  omega

lemma dspPrefix_run_D1 (k : ℕ) (rest : List WRInstr) (w : ℕ) (inp : List ℕ)
    (hw : 1 < 2 ^ w) (hD : inp.getD 1 0 = 1) (hDlt : inp.getD 1 0 < 2 ^ w)
    (h0 : rest[k]? = some (.const 2 0)) (h1 : rest[k + 1]? = some (.const 3 0)) :
    (wrStep (dspPrefix (7 + k) ++ rest) w (fun _ => 0))^[7] (wrInit w inp)
      = { wrInit w inp with pc := 9 + k } := by
  let e0 : WRCfg := wrInit w inp
  let e1 : WRCfg := { e0 with pc := 1, reg := Function.update e0.reg 3 (1 % 2 ^ w) }
  have q1 : wrStep (dspPrefix (7 + k) ++ rest) w (fun _ => 0) e0 = e1 :=
    step_const (s := e0) (pc := 0) rfl (dsp0 (7 + k) rest)
  let e2 : WRCfg := { e1 with pc := 2, reg := Function.update e1.reg 2 (e1.mem (e1.reg 3) % 2 ^ w) }
  have q2 : wrStep (dspPrefix (7 + k) ++ rest) w (fun _ => 0) e1 = e2 :=
    step_load (s := e1) (pc := 1) rfl (dsp1 (7 + k) rest)
  let e3 : WRCfg := { e2 with pc := 3, reg := Function.update e2.reg 3 (1 % 2 ^ w) }
  have q3 : wrStep (dspPrefix (7 + k) ++ rest) w (fun _ => 0) e2 = e3 :=
    step_const (s := e2) (pc := 2) rfl (dsp2 (7 + k) rest)
  let e4 : WRCfg := { e3 with pc := 4, reg := Function.update e3.reg 2 ((e3.reg 2 - e3.reg 3) % 2 ^ w) }
  have q4 : wrStep (dspPrefix (7 + k) ++ rest) w (fun _ => 0) e3 = e4 :=
    step_sub (s := e3) (pc := 3) rfl (dsp3 (7 + k) rest)
  have hreg2 : e4.reg 2 = 0 := by
    have h1' : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt hw
    have hDval : inp.getD (1 % 2 ^ w) 0 = 1 := by
      rw [h1']; exact hD
    simp only [e4, e3, e2, e1, e0, wrInit, Function.update_self,
      Function.update_of_ne (by decide : (2:ℕ) ≠ 3)]
    rw [hDval, h1']
    norm_num
  have hzero : e4.reg 2 = 0 := hreg2
  let e5 : WRCfg := { e4 with pc := 7 + k }
  have q5 : wrStep (dspPrefix (7 + k) ++ rest) w (fun _ => 0) e4 = e5 := by
    rw [step_jz (s := e4) (pc := 4) rfl (dsp4 (7 + k) rest)]
    simp only [e5, if_pos hzero]
  let e6 : WRCfg := { e5 with pc := 7 + k + 1, reg := Function.update e5.reg 2 (0 % 2 ^ w) }
  have q6 : wrStep (dspPrefix (7 + k) ++ rest) w (fun _ => 0) e5 = e6 :=
    step_const (s := e5) (pc := 7 + k) rfl (by
      rw [dsp_getElem?_rest (7 + k) k rest rfl]; exact h0)
  let e7 : WRCfg := { e6 with pc := 7 + k + 2, reg := Function.update e6.reg 3 (0 % 2 ^ w) }
  have q7 : wrStep (dspPrefix (7 + k) ++ rest) w (fun _ => 0) e6 = e7 :=
    step_const (s := e6) (pc := 7 + k + 1) rfl (by
      rw [dsp_getElem?_rest_succ k rest]; exact h1)
  have hfin : (wrStep (dspPrefix (7 + k) ++ rest) w (fun _ => 0))^[7] e0 = e7 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [q1, q2, q3, q4, q5, q6, q7]
  rw [hfin]
  simp only [e7, e6, e5, e4, e3, e2, e1, e0, wrInit]
  rw [WRCfg.mk.injEq]
  refine ⟨by omega, ?_, by simp, by simp⟩
  funext r
  by_cases h2 : r = 2
  · simp [Function.update, h2]
  · by_cases h3 : r = 3
    · simp [Function.update, h3]
    · simp [Function.update, h2, h3]

end
end OpenProblems.QEDM032

namespace OpenProblems.QEDM032

noncomputable section

lemma dispatcher_rest_D1 (P1 P2 : List WRInstr) :
    (relocProg 7 P2 ++ ([ .const 2 0, .const 3 0 ] ++ relocProg (9 + P2.length) P1))[P2.length]?
      = some (.const 2 0) := by
  rw [List.getElem?_append_right (by simp [relocProg_length])]
  rw [relocProg_length, Nat.sub_self]
  simp

lemma dispatcher_rest_D1_succ (P1 P2 : List WRInstr) :
    (relocProg 7 P2 ++ ([ .const 2 0, .const 3 0 ] ++ relocProg (9 + P2.length) P1))[P2.length + 1]?
      = some (.const 3 0) := by
  rw [List.getElem?_append_right (by simp [relocProg_length])]
  rw [relocProg_length, show P2.length + 1 - P2.length = 1 by omega]
  simp

lemma dispatcher_run_D2 (P1 P2 : List WRInstr) (w : ℕ) (inp : List ℕ) (t : ℕ) (out : List ℕ)
    (hWF : WFProg P2) (hw : 1 < 2 ^ w) (hD : 2 ≤ inp.getD 1 0)
    (hDlt : inp.getD 1 0 < 2 ^ w) (h : RunsFrom P2 w (wrInit w inp) t out) :
    RunsFrom (dispatcher P1 P2) w (wrInit w inp) (7 + t) out := by
  have hprefix := dspPrefix_run_D2 (7 + P2.length)
    (relocProg 7 P2 ++ ([ .const 2 0, .const 3 0 ] ++ relocProg (9 + P2.length) P1))
    w inp hw hD hDlt
  have hA : (dspPrefix (7 + P2.length)).length = 7 := dspPrefix_length _
  have hplace := runsFrom_place (dspPrefix (7 + P2.length))
    ([ .const 2 0, .const 3 0 ] ++ relocProg (9 + P2.length) P1) P2 7 w hA hWF
    (wrInit w inp) t out (by simpa [wrInit] using wf_length_pos hWF) h
  unfold RunsFrom
  simp only [dispatcher]
  rw [show 7 + t = t + 7 by omega, Function.iterate_add_apply, hprefix]
  exact hplace

lemma dispatcher_run_D1 (P1 P2 : List WRInstr) (w : ℕ) (inp : List ℕ) (t : ℕ) (out : List ℕ)
    (hWF : WFProg P1) (hw : 1 < 2 ^ w) (hD : inp.getD 1 0 = 1)
    (hDlt : inp.getD 1 0 < 2 ^ w) (h : RunsFrom P1 w (wrInit w inp) t out) :
    RunsFrom (dispatcher P1 P2) w (wrInit w inp) (7 + t) out := by
  have hprefix := dspPrefix_run_D1 P2.length
    (relocProg 7 P2 ++ ([ .const 2 0, .const 3 0 ] ++ relocProg (9 + P2.length) P1))
    w inp hw hD hDlt (dispatcher_rest_D1 P1 P2) (dispatcher_rest_D1_succ P1 P2)
  have hA : (dspPrefix (7 + P2.length) ++
      (relocProg 7 P2 ++ ([ .const 2 0, .const 3 0 ] : List WRInstr))).length = 9 + P2.length := by
    simp [dspPrefix_length, relocProg_length]
    omega
  have hplace := runsFrom_place
    (dspPrefix (7 + P2.length) ++ (relocProg 7 P2 ++ ([ .const 2 0, .const 3 0 ] : List WRInstr)))
    [] P1 (9 + P2.length) w hA hWF (wrInit w inp) t out
    (by simpa [wrInit] using wf_length_pos hWF) h
  unfold RunsFrom
  simp only [dispatcher]
  rw [show 7 + t = t + 7 by omega, Function.iterate_add_apply, hprefix]
  simpa [RunsFrom, List.append_assoc, wrInit] using hplace

end
end OpenProblems.QEDM032

namespace OpenProblems.QEDM032

noncomputable section

lemma WROK_mono {wc1 wc2 : ℕ} (h : wc1 ≤ wc2) {input : List ℕ} {w : ℕ}
    (hw : WROK wc2 input w) : WROK wc1 input w := by
  obtain ⟨h1, h2⟩ := hw
  constructor
  · have hmul : (wc1 + 1) * (Nat.log 2 (input.length + 1) + 1)
        ≤ (wc2 + 1) * (Nat.log 2 (input.length + 1) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · exact h2

lemma RunsWithin.mono {prog : List WRInstr} {w : ℕ} {input : List ℕ} {t₁ t₂ : ℕ} {out : List ℕ}
    (h : RunsWithin prog w input t₁ out) (ht : t₁ ≤ t₂) :
    RunsWithin prog w input t₂ out := by
  obtain ⟨hhalt, hout⟩ := h
  have hstep : ∀ k, (wrStep prog w (fun _ => 0))^[k]
      ((wrStep prog w (fun _ => 0))^[t₁] (wrInit w input))
      = (wrStep prog w (fun _ => 0))^[t₁] (wrInit w input) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, wrStep_halted prog w (fun _ => 0) _ hhalt]
  have hEq : (wrStep prog w (fun _ => 0))^[t₂] (wrInit w input)
      = (wrStep prog w (fun _ => 0))^[t₁] (wrInit w input) := by
    conv_lhs => rw [← Nat.sub_add_cancel ht]
    rw [Function.iterate_add_apply, hstep]
  constructor
  · rw [hEq]; exact hhalt
  · rw [hEq]; exact hout

lemma wrBudget_absorb {C1 C2 T : ℝ} (hC1 : 0 < C1) (hC2 : 0 < C2) (hT : 0 ≤ T) :
    7 + wrBudget C1 T ≤ wrBudget (C1 + C2 + 10) T := by
  unfold wrBudget
  rw [Nat.le_floor_iff (by nlinarith)]
  have hx : 0 ≤ C1 * T + C1 := by nlinarith
  have hxle : ((⌊C1 * T + C1⌋₊ : ℝ)) ≤ C1 * T + C1 := Nat.floor_le hx
  have hy : (10 : ℝ) ≤ (C2 + 10) * T + C2 + 10 := by nlinarith
  push_cast
  nlinarith

end
end OpenProblems.QEDM032

open OpenProblems.QEDM032

theorem solution (ε c y γ : ℝ) (hε : 0 < ε) (hc : 1 < c)
    (hy0 : 0 < y) (hy1 : y < 1) (hf : f y < 0) (hb : b c y < 0) (hγ : 0 < γ)
    (hγg : γ < -(max (f y) (b c y)) / (2 * Real.log 2))
    (hγε : A c + γ * Real.log 2 < Real.log 2 / ε) :
    ∀ K : ℕ, ∃ A : WRAlgo, ∃ C : ℝ, 0 < C ∧ ∀ (x : ThinInst ε K) (w : ℕ),
      WROK A.wc (x.enc) w →
      ∃ out : List ℕ,
        RunsWithin A.prog w (x.enc) (wrBudget C (offlineCost c y x.N x.D x.pairs.length)) out ∧
        (ThinProd ε K).Correct x out := by
  intro K
  obtain ⟨A1, C1, hC1, hWF1, h1⟩ :=
    OpenProblems.QEDM032.thin_prod_offline_algorithm_d1 ε c y γ hε hc hy0 hy1 hf hb hγ hγg hγε K
  obtain ⟨A2, C2, hC2, hWF2, h2⟩ :=
    OpenProblems.QEDM032.thin_prod_offline_algorithm_recursion ε c y γ hε hc hy0 hy1 hf hb hγ hγg hγε K
  refine ⟨⟨OpenProblems.QEDM032.dispatcher A1.prog A2.prog, max A1.wc A2.wc⟩,
    C1 + C2 + 10, by positivity, ?_⟩
  intro x w hw
  have hw1 : WROK A1.wc x.enc w :=
    OpenProblems.QEDM032.WROK_mono (Nat.le_max_left _ _) hw
  have hw2 : WROK A2.wc x.enc w :=
    OpenProblems.QEDM032.WROK_mono (Nat.le_max_right _ _) hw
  have hT : 0 ≤ offlineCost c y x.N x.D x.pairs.length := by
    unfold offlineCost leafOps encodingOps setupOps
    positivity
  have hDval : x.enc.getD 1 0 = x.D := by
    simp [ThinInst.enc]
  have hDlt : x.enc.getD 1 0 < 2 ^ w := by
    rw [hDval]
    have hmem : x.D ∈ x.enc := by
      simp [ThinInst.enc]
    exact hw.2 x.D hmem
  have hwne : w ≠ 0 := by
    have h1 := hw.1
    have h4 : 0 < (max A1.wc A2.wc + 1) * (Nat.log 2 (x.enc.length + 1) + 1) :=
      Nat.mul_pos (by omega) (by omega)
    exact ne_of_gt (lt_of_lt_of_le h4 h1)
  have h1lt : 1 < 2 ^ w := Nat.one_lt_two_pow hwne
  by_cases hD1 : x.D = 1
  · obtain ⟨out, hrun, hcorr⟩ := h1 x hD1 w hw1
    refine ⟨out, ?_, hcorr⟩
    have hdisp := OpenProblems.QEDM032.dispatcher_run_D1 A1.prog A2.prog w x.enc
      (wrBudget C1 (offlineCost c y x.N x.D x.pairs.length)) out hWF1 h1lt hD1 hDlt hrun
    exact (OpenProblems.QEDM032.RunsWithin.mono hdisp
      (OpenProblems.QEDM032.wrBudget_absorb hC1 hC2 hT))
  · have hD2 : 2 ≤ x.D := by have := x.hD.1; omega
    obtain ⟨out, hrun, hcorr⟩ := h2 x hD2 w hw2
    refine ⟨out, ?_, hcorr⟩
    have hdisp := OpenProblems.QEDM032.dispatcher_run_D2 A1.prog A2.prog w x.enc
      (wrBudget C2 (offlineCost c y x.N x.D x.pairs.length)) out hWF2 h1lt hD2 hDlt hrun
    have hb := OpenProblems.QEDM032.wrBudget_absorb hC2 hC1 hT
    rw [show C2 + C1 + 10 = C1 + C2 + 10 by ring] at hb
    exact (OpenProblems.QEDM032.RunsWithin.mono hdisp hb)
