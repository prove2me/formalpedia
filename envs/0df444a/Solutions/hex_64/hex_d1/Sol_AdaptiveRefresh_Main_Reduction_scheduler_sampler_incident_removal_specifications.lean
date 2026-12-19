-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_sampler_incident_removal_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-18T16:18:11.952246+00:00
-- url     : https://prove2.me/submissions/39cc40c4-7033-4154-88a2-8375f7d19430

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

section
open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation




section

open scoped Matrix.Norms.L2Operator

open MeasureTheory AdaptiveRefresh.Main

set_option autoImplicit false




open MeasureTheory


end


section

namespace AdaptiveRefresh.Main.RAMImplementation

end AdaptiveRefresh.Main.RAMImplementation

end


section

open MeasureTheory


open MeasureTheory



open MeasureTheory


open MeasureTheory


end

section

open scoped BigOperators


end

section

open VehicleRoutingSurvey.Routing


end

section

namespace AdaptiveRefresh.Main.RAMImplementation

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem sampledDeleteKernel_length :
    sampledDeleteKernel.length = 85 := by
  simp [sampledDeleteKernel, delMetaLoadCode, delMetaWriteCode, delCopyCode,
    delDegLinkCode, halfUnlinkKernel, delMidCode]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open scoped Matrix.Norms.L2Operator




end

section

open VehicleRoutingSurvey.Routing


end

section

open AdaptiveRefresh.Main


end

section

open VehicleRoutingSurvey.Routing


end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem removeIncidentKernel_length :
    removeIncidentKernel.length = 94 := by
  simp [removeIncidentKernel, removeIncidentHeaderCode, sampledDeleteKernel_length]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing


end

section

open VehicleRoutingSurvey.Routing


end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem removeIncidentLoopCode_length : removeIncidentLoopCode.length = 93 := by
  simp [removeIncidentLoopCode, removeIncidentKernel_length]

private def instrNoHaltLe93 : ArithmeticInstruction → Bool
  | .natBranch _ _ yes no => decide (yes ≤ 93 ∧ no ≤ 93)
  | .realBranch _ _ yes no => decide (yes ≤ 93 ∧ no ≤ 93)
  | .jump t => decide (t ≤ 93)
  | .halt => false
  | _ => true

private theorem removeIncidentLoopCode_targets_le93 :
    ∀ i ∈ removeIncidentLoopCode, instrNoHaltLe93 i = true := by
  decide

private theorem removeIncident_step_lt93 (s : ArithmeticState)
    (hpc : s.pc < 93) (hh : s.halted = false) :
    let s1 := arithmeticStep removeIncidentKernel s
    s1.pc ≤ 93 ∧ s1.halted = false ∧ arithmeticStep removeIncidentLoopCode s = s1 := by
  have hfit : s.pc < removeIncidentLoopCode.length := by
    rw [removeIncidentLoopCode_length]; exact hpc
  have hgetL : removeIncidentLoopCode[s.pc]? = some removeIncidentLoopCode[s.pc] :=
    List.getElem?_eq_getElem hfit
  have hgetK : removeIncidentKernel[s.pc]? = some removeIncidentLoopCode[s.pc] := by
    rw [← hgetL, removeIncidentLoopCode, List.getElem?_take_of_lt hpc]
  have hchk := removeIncidentLoopCode_targets_le93 _ (List.getElem_mem hfit)
  refine ⟨?_, ?_, ?_⟩
  · cases h : removeIncidentLoopCode[s.pc] <;>
      simp [h, instrNoHaltLe93, Bool.and_eq_true, decide_eq_true_eq] at hchk <;>
      simp [arithmeticStep, hh, hgetK, h] <;>
      (try split) <;> omega
  · cases h : removeIncidentLoopCode[s.pc] <;>
      simp [h, instrNoHaltLe93, Bool.and_eq_true, decide_eq_true_eq] at hchk <;>
      simp [arithmeticStep, hh, hgetK, h]
  · cases h : removeIncidentLoopCode[s.pc] <;>
      simp [arithmeticStep, hh, hgetL, hgetK, h]

private theorem removeIncident_halt_at93 (s : ArithmeticState)
    (hpc : s.pc = 93) (hh : s.halted = false) :
    ∀ n, 1 ≤ n → (arithmeticStep removeIncidentKernel)^[n] s = {s with halted := true} := by
  have hget93 : removeIncidentKernel[93]? = some .halt := by
    simp only [removeIncidentKernel, List.append_assoc]
    rw [List.getElem?_append_right (by simp [removeIncidentHeaderCode])]
    have hlen1 : removeIncidentHeaderCode.length = 7 := rfl
    have hlen2 : (sampledDeleteKernel.map (relocateArithmetic 7)).length = 85 := by
      simp [sampledDeleteKernel_length]
    rw [List.getElem?_append_right (by omega)]
    simp [hlen1, hlen2]
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp [Function.iterate_one, arithmeticStep, hpc, hh, hget93]
    | succ m =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      simp [arithmeticStep]

end AdaptiveRefresh.Main.RAMImplementation

end

private abbrev heightIncident_removeIncident_step_lt93 := @AdaptiveRefresh.Main.RAMImplementation.removeIncident_step_lt93

private abbrev heightIncident_removeIncident_halt_at93 := @AdaptiveRefresh.Main.RAMImplementation.removeIncident_halt_at93
end

section
open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation



section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation



end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing


end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem removeIncident_base_case (b : SampledBases) (s : ArithmeticState) (v : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0) (h10 : s.nr 10 = v)
    (h104 : s.nr 104 = b.headHBase)
    (hhead : s.nm (b.headHBase + v) = 0) :
    ∃ s', (arithmeticStep removeIncidentKernel)^[5] s = s' ∧
      s'.halted = true ∧ s'.nm = s.nm ∧ s'.rm = s.rm ∧ s'.rr = s.rr ∧
      (∀ r < 10, s'.nr r = s.nr r) ∧ s'.nr 10 = v ∧
      (∀ r, 40 ≤ r → r < 90 → s'.nr r = s.nr r) ∧
      (∀ r, 100 ≤ r → s'.nr r = s.nr r) := by
  have hget : ∀ i (hi : i < 7), removeIncidentKernel[i]? =
      some (removeIncidentHeaderCode[i]'(by simpa [removeIncidentHeaderCode] using hi)) := by
    intro i hi
    simp only [removeIncidentKernel, List.append_assoc]
    rw [List.getElem?_append_left (by simp [removeIncidentHeaderCode]; omega), List.getElem?_eq_getElem]
  have hget93 : removeIncidentKernel[93]? = some .halt := by
    simp only [removeIncidentKernel, List.append_assoc]
    rw [List.getElem?_append_right (by simp [removeIncidentHeaderCode])]
    have hlen : removeIncidentHeaderCode.length = 7 := rfl
    have hlen2 : (sampledDeleteKernel.map (relocateArithmetic 7)).length = 85 := by
      simp [sampledDeleteKernel_length]
    rw [List.getElem?_append_right (by omega)]
    simp [hlen, hlen2]
  have hrun4 : (arithmeticStep removeIncidentKernel)^[4] s =
      {s with pc := 93, nr := Function.update s.nr 11 0} := by
    have hs0 : removeIncidentKernel[0]? = some (.natAdd 11 0 104) := hget 0 (by omega)
    have hs1 : removeIncidentKernel[1]? = some (.natAdd 11 11 10) := hget 1 (by omega)
    have hs2 : removeIncidentKernel[2]? = some (.natLoad 11 11) := hget 2 (by omega)
    have hs3 : removeIncidentKernel[3]? = some (.natBranch 11 0 93 4) := hget 3 (by omega)
    simp [Function.iterate_succ_apply', arithmeticStep, hpc, hh, hs0, hs1, hs2, hs3,
      h0, h10, h104, hhead, Function.update_self]
  refine ⟨{s with pc := 93, halted := true, nr := Function.update s.nr 11 0}, ?_, rfl, rfl, rfl, rfl,
    fun r hr => ?_, ?_, fun r hr1 hr2 => ?_, fun r hr => ?_⟩
  · rw [show (5 : ℕ) = 1 + 4 by rfl, Function.iterate_add_apply, hrun4]
    simp [arithmeticStep, hh, hget93]
  · simp [Function.update_apply, show r ≠ 11 by omega]
  · simp [Function.update_apply, h10]
  · simp [Function.update_apply, show r ≠ 11 by omega]
  · simp [Function.update_apply, show r ≠ 11 by omega]

private theorem removeIncident_step_header (b : SampledBases) (s : ArithmeticState) (v h idx : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0) (h10 : s.nr 10 = v)
    (h104 : s.nr 104 = b.headHBase) (h110 : s.nr 110 = b.halfEdgeIdxBase)
    (hhead : s.nm (b.headHBase + v) = h) (hhpos : 0 < h)
    (hidx : s.nm (b.halfEdgeIdxBase + h) = idx) :
    ∃ s1, (arithmeticStep removeIncidentKernel)^[7] s = s1 ∧
      s1.pc = 7 ∧ s1.halted = false ∧ s1.nm = s.nm ∧ s1.rm = s.rm ∧ s1.rr = s.rr ∧
      (∀ r < 10, s1.nr r = s.nr r) ∧ s1.nr 10 = v ∧
      (∀ r, 40 ≤ r → r < 90 → s1.nr r = s.nr r) ∧
      (∀ r, 100 ≤ r → s1.nr r = s.nr r) ∧ s1.nr 20 = idx := by
  have hget : ∀ i (hi : i < 7), removeIncidentKernel[i]? =
      some (removeIncidentHeaderCode[i]'(by simpa [removeIncidentHeaderCode] using hi)) := by
    intro i hi
    simp only [removeIncidentKernel, List.append_assoc]
    rw [List.getElem?_append_left (by simp [removeIncidentHeaderCode]; omega), List.getElem?_eq_getElem]
  have hne0 : h ≠ 0 := by omega
  have hrun : (arithmeticStep removeIncidentKernel)^[7] s =
      { pc := 7,
        nr := Function.update (Function.update (Function.update s.nr 11 h) 12 (b.halfEdgeIdxBase + h)) 20 idx,
        rr := s.rr, nm := s.nm, rm := s.rm, halted := s.halted } := by
    have hs0 : removeIncidentKernel[0]? = some (.natAdd 11 0 104) := hget 0 (by omega)
    have hs1 : removeIncidentKernel[1]? = some (.natAdd 11 11 10) := hget 1 (by omega)
    have hs2 : removeIncidentKernel[2]? = some (.natLoad 11 11) := hget 2 (by omega)
    have hs3 : removeIncidentKernel[3]? = some (.natBranch 11 0 93 4) := hget 3 (by omega)
    have hs4 : removeIncidentKernel[4]? = some (.natAdd 12 0 110) := hget 4 (by omega)
    have hs5 : removeIncidentKernel[5]? = some (.natAdd 12 12 11) := hget 5 (by omega)
    have hs6 : removeIncidentKernel[6]? = some (.natLoad 20 12) := hget 6 (by omega)
    simp [Function.iterate_succ_apply', arithmeticStep, hpc, hh, hs0, hs1, hs2, hs3, hs4, hs5, hs6,
      h0, h10, h104, h110, hhead, hne0, hidx, Function.update_self]
  refine ⟨_, hrun, rfl, hh, rfl, rfl, rfl, fun r hr => ?_, ?_, fun r hr1 hr2 => ?_, fun r hr => ?_, ?_⟩
  · simp [Function.update_apply, show r ≠ 11 by omega, show r ≠ 12 by omega, show r ≠ 20 by omega]
  · simp [Function.update_apply, h10]
  · simp [Function.update_apply, show r ≠ 11 by omega, show r ≠ 12 by omega, show r ≠ 20 by omega]
  · simp [Function.update_apply, show r ≠ 11 by omega, show r ≠ 12 by omega, show r ≠ 20 by omega]
  · simp [Function.update_apply]

end AdaptiveRefresh.Main.RAMImplementation

end

private abbrev heightIncident_removeIncident_base_case := @AdaptiveRefresh.Main.RAMImplementation.removeIncident_base_case

private abbrev heightIncident_sampledDeleteKernel_length := @AdaptiveRefresh.Main.RAMImplementation.sampledDeleteKernel_length

private abbrev heightIncident_removeIncident_step_header := @AdaptiveRefresh.Main.RAMImplementation.removeIncident_step_header
end

set_option autoImplicit false

open VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem solution :
  (∀ (s : ArithmeticState)
    (hpc : s.pc < 93) (hh : s.halted = false),
    let s1 := arithmeticStep removeIncidentKernel s
    s1.pc ≤ 93 ∧ s1.halted = false ∧ arithmeticStep removeIncidentLoopCode s = s1) ∧
  (∀ (s : ArithmeticState)
    (hpc : s.pc = 93) (hh : s.halted = false),
    ∀ n, 1 ≤ n → (arithmeticStep removeIncidentKernel)^[n] s = {s with halted := true}) ∧
  (∀ (b : SampledBases) (s : ArithmeticState) (v : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0) (h10 : s.nr 10 = v)
    (h104 : s.nr 104 = b.headHBase)
    (hhead : s.nm (b.headHBase + v) = 0),
    ∃ s', (arithmeticStep removeIncidentKernel)^[5] s = s' ∧
      s'.halted = true ∧ s'.nm = s.nm ∧ s'.rm = s.rm ∧ s'.rr = s.rr ∧
      (∀ r < 10, s'.nr r = s.nr r) ∧ s'.nr 10 = v ∧
      (∀ r, 40 ≤ r → r < 90 → s'.nr r = s.nr r) ∧
      (∀ r, 100 ≤ r → s'.nr r = s.nr r)) ∧
  (sampledDeleteKernel.length = 85) ∧
  (∀ (b : SampledBases) (s : ArithmeticState) (v h idx : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0) (h10 : s.nr 10 = v)
    (h104 : s.nr 104 = b.headHBase) (h110 : s.nr 110 = b.halfEdgeIdxBase)
    (hhead : s.nm (b.headHBase + v) = h) (hhpos : 0 < h)
    (hidx : s.nm (b.halfEdgeIdxBase + h) = idx),
    ∃ s1, (arithmeticStep removeIncidentKernel)^[7] s = s1 ∧
      s1.pc = 7 ∧ s1.halted = false ∧ s1.nm = s.nm ∧ s1.rm = s.rm ∧ s1.rr = s.rr ∧
      (∀ r < 10, s1.nr r = s.nr r) ∧ s1.nr 10 = v ∧
      (∀ r, 40 ≤ r → r < 90 → s1.nr r = s.nr r) ∧
      (∀ r, 100 ≤ r → s1.nr r = s.nr r) ∧ s1.nr 20 = idx) :=
  ⟨@heightIncident_removeIncident_step_lt93,
   @heightIncident_removeIncident_halt_at93,
   @heightIncident_removeIncident_base_case,
   @heightIncident_sampledDeleteKernel_length,
   @heightIncident_removeIncident_step_header⟩

#print axioms solution
