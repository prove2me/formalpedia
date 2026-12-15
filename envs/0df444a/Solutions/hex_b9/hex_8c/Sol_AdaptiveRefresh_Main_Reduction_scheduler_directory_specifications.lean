-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_directory_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-15T21:13:48.279682+00:00
-- url     : https://prove2.me/submissions/2d42d47d-8661-433a-b7f3-33d9332435a0

import Definitions.hex_cc.hex_ea.Def_AdaptiveRefresh_Main_Reduction_SchedulerDirectory
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private directoryPrelude directoryTail from Definitions.hex_cc.hex_ea.Def_AdaptiveRefresh_Main_Reduction_SchedulerDirectory

namespace AdaptiveRefresh.Main.Reduction

theorem imported_contextAddress_injective : (∀ {bits c₁ c₂ a₁ a₂ : ℕ}
    (hc₁ : c₁ < 2 ^ bits) (hc₂ : c₂ < 2 ^ bits)
    (h : contextAddress bits c₁ a₁ = contextAddress bits c₂ a₂),
    c₁ = c₂ ∧ a₁ = a₂) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.1

theorem imported_contextAddressCode_correct : (∀ (tail : List ArithmeticInstruction)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false),
    let t := (arithmeticStep (contextAddressCode ++ tail))^[4 * s.nr 2 + 6] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 4 = contextAddress (s.nr 2) (s.nr 1) (s.nr 0) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.nr 7 = s.nr 7 ∧ t.rr = s.rr) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.1

theorem imported_contextAddressCode_registers : (∀ (s : ArithmeticState) (steps reg : ℕ)
    (hr : reg < 3 ∨ 7 ≤ reg),
    let t := (arithmeticStep contextAddressCode)^[steps] s
    t.nr reg = s.nr reg ∧ t.rr = s.rr) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.1

theorem imported_relocateBranch_liveRun : (∀ (leading block trailing : List ArithmeticInstruction)
    (s : ArithmeticState) (steps : ℕ)
    (h : ((arithmeticStep block)^[steps] s).halted = false),
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s)) :=
  instruction_block_specifications.2.2.2.2.2.2.2.1

theorem pieceDirectoryAddress_injective (s : ArithmeticState) :
    Function.Injective (pieceDirectoryAddress s) := by
  intro j k same
  have positive : 0 < 2^s.nr 2 := by positivity
  have equal := (imported_contextAddress_injective positive positive same).2
  omega

theorem pieceDirectoryAddress_separate (s : ArithmeticState) (key ctx i : ℕ)
    (live : 0 < ctx) (fits : ctx < 2^s.nr 2) :
    pieceDirectoryAddress s key ≠ contextAddress (s.nr 2) ctx (s.nr 56+i) := by
  intro same
  have positive : 0 < 2^s.nr 2 := by positivity
  exact (Nat.ne_of_gt live) (imported_contextAddress_injective positive fits same).1.symm

theorem pieceContextAddress_ne_packedPositionAddress (s : ArithmeticState) (key id : ℕ) :
    pieceContextAddress s key ≠ packedPositionAddress s id := by
  intro eq
  have different := pieceDirectoryAddress_injective s eq
  omega

theorem pieceDirectoryCode_correct (s : ArithmeticState) (store : Bool)
    (hp : s.pc = 0) (hl : s.halted = false) :
    let t := (arithmeticStep (pieceDirectoryCode store))^[4*s.nr 2+10] s
    let a := pieceDirectoryAddress s (s.nr 27)
    t.pc = 13 ∧ t.halted = false ∧ t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧ t.nr 56 = s.nr 56 ∧
      t.nr 4 = a ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, 8 < j → j ≠ 26 → t.nr j = s.nr j) ∧
      (if store then t.nm = Function.update s.nm a (s.nr 26)
       else t.nm = s.nm ∧ t.nr 26 = s.nm a) := by
  let P := pieceDirectoryCode store
  let f := arithmeticStep P
  let p := directoryPrelude
  let q := directoryTail store
  let addr := s.nr 56 + 2*s.nr 27
  let u : ArithmeticState := {s with pc := 0,nr := Function.update s.nr 0 addr}
  have sum : s.nr 56 + (s.nr 27 + s.nr 27) = addr := by dsimp [addr]; omega
  have setup : f^[2] s = shiftPC p.length u := by
    have h0 : P[0]? = some (.natAdd 0 27 27) := rfl
    have h1 : P[1]? = some (.natAdd 0 56 0) := rfl
    simp [f,p,u,shiftPC,directoryPrelude,Function.iterate_succ_apply',arithmeticStep,hp,hl,h0,h1,sum]
  let ticks := 4*s.nr 2+6
  let v := (arithmeticStep contextAddressCode)^[ticks] u
  obtain ⟨pos,live,address,nat,real,_,rr⟩ := imported_contextAddressCode_correct [] u rfl hl
  change v.pc = 9 at pos
  change v.halted = false at live
  change v.nr 4 = contextAddress (u.nr 2) (u.nr 1) (u.nr 0) at address
  change v.nm = s.nm at nat
  change v.rm = s.rm at real
  change v.rr = s.rr at rr
  have keep (j : ℕ) (hj : j < 3 ∨ 6 < j) : v.nr j = u.nr j :=
    (imported_contextAddressCode_registers u ticks j hj).1
  have run := imported_relocateBranch_liveRun p contextAddressCode q u ticks live
  change f^[ticks] (shiftPC p.length u) = shiftPC p.length v at run
  dsimp only
  rw [show 4*s.nr 2+10 = 2+(ticks+2) by omega,Function.iterate_add_apply,
    Function.iterate_add_apply,show arithmeticStep (pieceDirectoryCode store) = f from rfl,setup,run]
  have removed : v.nr 4 - s.nr 1 = pieceDirectoryAddress s (s.nr 27) := by
      rw [address]
      simp [pieceDirectoryAddress,contextAddress,u,addr]
  have h11 : P[11]? = some (.natSub 4 4 1) := by cases store <;> rfl
  have h12 : P[12]? = some (if store then .natStore 4 26 else .natLoad 26 4) := by cases store <;> rfl
  cases store <;> simp [f,shiftPC,show p.length = 2 from rfl,
    Function.iterate_succ_apply',arithmeticStep,pos,live,h11,h12,nat,real,rr,removed,
    keep 1 (by decide),keep 2 (by decide),keep 26 (by decide),keep 56 (by decide),u]
  all_goals
    intro j high notValue
    simp [notValue,Function.update_of_ne (by omega : j ≠ 4),keep j (by omega),u,
      Function.update_of_ne (by omega : j ≠ 0)]

end AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (s : ArithmeticState),
    Function.Injective (pieceDirectoryAddress s)) ∧
  (∀ (s : ArithmeticState) (key ctx i : ℕ)
    (live : 0 < ctx) (fits : ctx < 2^s.nr 2),
    pieceDirectoryAddress s key ≠ contextAddress (s.nr 2) ctx (s.nr 56+i)) ∧
  (∀ (s : ArithmeticState) (key id : ℕ),
    pieceContextAddress s key ≠ packedPositionAddress s id) ∧
  (∀ (s : ArithmeticState) (store : Bool)
    (hp : s.pc = 0) (hl : s.halted = false),
    let t := (arithmeticStep (pieceDirectoryCode store))^[4*s.nr 2+10] s
    let a := pieceDirectoryAddress s (s.nr 27)
    t.pc = 13 ∧ t.halted = false ∧ t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧ t.nr 56 = s.nr 56 ∧
      t.nr 4 = a ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, 8 < j → j ≠ 26 → t.nr j = s.nr j) ∧
      (if store then t.nm = Function.update s.nm a (s.nr 26)
       else t.nm = s.nm ∧ t.nr 26 = s.nm a)) :=
  ⟨@pieceDirectoryAddress_injective,
    @pieceDirectoryAddress_separate,
    @pieceContextAddress_ne_packedPositionAddress,
    @pieceDirectoryCode_correct⟩

#print axioms solution
