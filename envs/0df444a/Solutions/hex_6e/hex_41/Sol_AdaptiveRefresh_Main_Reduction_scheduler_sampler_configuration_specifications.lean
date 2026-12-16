-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_sampler_configuration_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-15T23:05:06.310153+00:00
-- url     : https://prove2.me/submissions/e6ce3ad1-c3ef-49a7-86fb-0db862b8e665

import Definitions.hex_15.hex_67.Def_AdaptiveRefresh_Main_Reduction_SchedulerSamplerConfiguration

set_option autoImplicit false
open VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

theorem samplingStrengthCode_correct (s : ArithmeticState) (K bits : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false) (hb : s.rr 2 = (bits : ℝ)) :
    let t := (arithmeticStep (samplingStrengthCode K))^[4] s
    t.pc = 4 ∧ t.halted = false ∧ t.rr 62 = (10000*(K*bits^2) : ℕ) ∧ t.rr 63 = 0 ∧
      t.nr = s.nr ∧ t.nm = s.nm ∧ t.rm = s.rm := by
  simp [samplingStrengthCode,arithmeticStep,Function.iterate_succ_apply',hp,hl,hb] <;> ring

/-- Changing an unused real register commutes with one ordinary RAM step.
The history depends only on the operands the instruction actually reads. -/
theorem onlineStep_unusedRealParameter (P : OnlineProgram) (n m b T : ℕ) (η : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (r : ℕ) (x : ℝ) (s : InteractionState)
    (unused : ∀ op, P[s.machine.pc]? = some op → r ∉ realOperands op) :
    onlineStep P n m b T η G dec S ω (supplyRealParameter r x s) =
      supplyRealParameter r x (onlineStep P n m b T η G dec S ω s) := by
  by_cases stopped : s.done = true ∨ s.machine.halted = true
  · simp [supplyRealParameter,onlineStep,stopped]
  cases fetch : P[s.machine.pc]? with
  | none => simp [supplyRealParameter,onlineStep,stopped,fetch]
  | some op =>
    have clean := unused op fetch
    cases op with
    | core ins =>
      have live : s.machine.halted = false := by
        cases h : s.machine.halted <;> simp_all
      cases ins <;>
        simp [realOperands] at clean <;>
        simp [supplyRealParameter,onlineStep,stopped,live,fetch,arithmeticStep,Function.update_apply,
          ne_comm,clean] <;> try (split <;> simp_all) <;> apply Function.update_comm <;> tauto
    | yield =>
      let H := readOutput s.machine
      let hist : History := (s.history.1 ++ [s.work+1,H.length] ++ H.flatMap (fun e => [e.id,e.u,e.v]),
        s.history.2.1 ++ H.map Edge.weight,s.history.2.2)
      have out : readOutput (supplyRealParameter r x s).machine = H := rfl
      by_cases last : T ≤ s.outputs.length
      · simp [supplyRealParameter,onlineStep,stopped,fetch,out,readOutput,last]
      · cases update : deliver n m b dec s.G (S hist) <;>
          simp [hist,H,readOutput] at update <;>
          simp [supplyRealParameter,onlineStep,stopped,fetch,readOutput,last,update]
    | _ =>
      simp [realOperands] at clean
      simp [supplyRealParameter,onlineStep,stopped,fetch,ne_comm,clean] <;> apply Function.update_comm <;> tauto

set_option maxRecDepth 8192 in
/-- The first use sets the initial sampling rate. The second reconstructs
the maximum degree from the inverse sampling rate. -/
theorem sampledStrength_locations (K : ℕ) :
    (sampledRefreshProgram K)[126]? = some (.core (.realConst 61 ((10000*K : ℕ) : ℚ))) ∧
    (sampledRefreshProgram K)[316]? = some (.core (.realConst 144 ((10000*K : ℕ) : ℚ))) := by
  constructor <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem sampledStrength_replace (K : ℕ) :
    ((sampledRefreshProgram 0).set 126 (.core (.realConst 61 ((10000*K : ℕ) : ℚ)))).set 316
      (.core (.realConst 144 ((10000*K : ℕ) : ℚ))) = sampledRefreshProgram K := by
  rfl

theorem configurableAdditive_step (K coefficient zero n m b T : ℕ) (η : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (scale : s.machine.rr coefficient = (10000*K : ℕ)) (hzero : s.machine.rr zero = 0) :
    onlineStep (configurableAdditiveProgram coefficient zero) n m b T η G dec S ω s =
      onlineStep (sampledRefreshProgram K) n m b T η G dec S ω s := by
  let A := configurableAdditiveProgram coefficient zero
  let B := sampledRefreshProgram K
  have in126 := (List.getElem?_eq_some_iff.mp (sampledStrength_locations 0).1).1
  have in316 := (List.getElem?_eq_some_iff.mp (sampledStrength_locations 0).2).1
  have pa : A[126]? = some (.core (.realAdd 61 coefficient zero)) := by
    simp [A,configurableAdditiveProgram,List.getElem?_set_self in126]
  have pb : A[316]? = some (.core (.realAdd 144 coefficient zero)) := by
    unfold A configurableAdditiveProgram
    apply List.getElem?_set_self
    simpa using in316
  change onlineStep A n m b T η G dec S ω s = onlineStep B n m b T η G dec S ω s
  by_cases done : s.done = true
  · simp [onlineStep,done]
  by_cases halt : s.machine.halted = true
  · simp [onlineStep,halt]
  by_cases here : s.machine.pc = 126
  · simp [onlineStep,arithmeticStep,done,halt,here,pa,B,(sampledStrength_locations K).1,scale,hzero]
  by_cases there : s.machine.pc = 316
  · simp [onlineStep,arithmeticStep,done,halt,there,pb,B,(sampledStrength_locations K).2,scale,hzero]
  have same : A[s.machine.pc]? = B[s.machine.pc]? := by
    simp [A,configurableAdditiveProgram,B,← sampledStrength_replace K,Ne.symm here,Ne.symm there]
  cases fetch : B[s.machine.pc]? with
  | none => simp [onlineStep,done,halt,fetch,same]
  | some op =>
    cases op <;> simp [onlineStep,done,halt,fetch,same,arithmeticStep]


set_option maxRecDepth 8192 in
private theorem samplingScratchRegisters :
    ((sampledRefreshProgram 0).all fun op =>
      decide (2000 ∉ realOperands op ∧ 2001 ∉ realOperands op)) = true := by
  decide

private theorem sampledScratchUnused (K pc : ℕ) {op : OnlineInstruction}
    (h : (sampledRefreshProgram K)[pc]? = some op) :
    2000 ∉ realOperands op ∧ 2001 ∉ realOperands op := by
  by_cases first : pc = 126
  · subst pc
    rw [(sampledStrength_locations K).1] at h
    cases h
    simp [realOperands]
  by_cases second : pc = 316
  · subst pc
    rw [(sampledStrength_locations K).2] at h
    cases h
    simp [realOperands]
  have found : (sampledRefreshProgram 0)[pc]? = some op := by
    simpa only [← sampledStrength_replace K,List.getElem?_set_ne (Ne.symm first),
      List.getElem?_set_ne (Ne.symm second)] using h
  exact of_decide_eq_true (List.all_eq_true.mp samplingScratchRegisters op (List.mem_of_getElem? found))

/-- The fixed instruction list has exactly the standalone execution with
the selected coefficient. The two reserved registers remain private. -/
theorem configurableAdditive_run (K n m b T : ℕ) (η : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (ticks : ℕ) :
    let supply := supplyRealParameter 2000 (10000*K : ℕ) ∘ supplyRealParameter 2001 0
    let configured := onlineStep (configurableAdditiveProgram 2000 2001) n m b T η G dec S ω
    let sampled := onlineStep (sampledRefreshProgram K) n m b T η G dec S ω
    configured^[ticks] (supply s) = supply (sampled^[ticks] s) := by
  let supply := supplyRealParameter 2000 (10000*K : ℕ) ∘ supplyRealParameter 2001 0
  let configured := onlineStep (configurableAdditiveProgram 2000 2001) n m b T η G dec S ω
  let sampled := onlineStep (sampledRefreshProgram K) n m b T η G dec S ω
  change configured^[ticks] (supply s) = supply (sampled^[ticks] s)
  induction ticks with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    let t := sampled^[k] s
    have l : (supply t).machine.rr 2000 = (10000*K : ℕ) := by simp [supply,supplyRealParameter]
    have z : (supply t).machine.rr 2001 = 0 := by simp [supply,supplyRealParameter,Function.update_apply]
    change configured (supply t) = supply (sampled t)
    rw [show configured (supply t) = sampled (supply t) from
      configurableAdditive_step K 2000 2001 n m b T η G dec S ω (supply t) l z]
    change sampled (supplyRealParameter 2000 _ (supplyRealParameter 2001 0 t)) =
      supplyRealParameter 2000 _ (supplyRealParameter 2001 0 (sampled t))
    rw [show sampled (supplyRealParameter 2000 _ (supplyRealParameter 2001 0 t)) =
        supplyRealParameter 2000 _ (sampled (supplyRealParameter 2001 0 t)) from
      onlineStep_unusedRealParameter _ n m b T η G dec S ω 2000 _ _
        (fun _ h => (sampledScratchUnused K _ h).1)]
    rw [show sampled (supplyRealParameter 2001 0 t) = supplyRealParameter 2001 0 (sampled t) from
      onlineStep_unusedRealParameter _ n m b T η G dec S ω 2001 0 t
        (fun _ h => (sampledScratchUnused K _ h).2)]

theorem configurableAdditive_yield_iff (strength pc : ℕ) :
    (configurableAdditiveProgram 2000 2001)[pc]? = some .yield ↔ (sampledRefreshProgram strength)[pc]? = some .yield := by
  have at126 := (List.getElem?_eq_some_iff.mp (sampledStrength_locations 0).1).1
  have at316 := (List.getElem?_eq_some_iff.mp (sampledStrength_locations 0).2).1
  have a : (configurableAdditiveProgram 2000 2001)[126]? = some (.core (.realAdd 61 2000 2001)) := by
    simp [configurableAdditiveProgram,List.getElem?_set_self at126]
  have b : (configurableAdditiveProgram 2000 2001)[316]? = some (.core (.realAdd 144 2000 2001)) := by
    unfold configurableAdditiveProgram
    apply List.getElem?_set_self
    simpa using at316
  by_cases first : pc = 126
  · simp [first,a,(sampledStrength_locations strength).1]
  by_cases second : pc = 316
  · simp [second,b,(sampledStrength_locations strength).2]
  simp [configurableAdditiveProgram,← sampledStrength_replace strength,Ne.symm first,Ne.symm second]

#print axioms configurableAdditive_run

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (s : ArithmeticState) (K bits : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false) (hb : s.rr 2 = (bits : ℝ)),
    let t := (arithmeticStep (samplingStrengthCode K))^[4] s
    t.pc = 4 ∧ t.halted = false ∧ t.rr 62 = (10000*(K*bits^2) : ℕ) ∧ t.rr 63 = 0 ∧
      t.nr = s.nr ∧ t.nm = s.nm ∧ t.rm = s.rm) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (η : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (r : ℕ) (x : ℝ) (s : InteractionState)
    (unused : ∀ op, P[s.machine.pc]? = some op → r ∉ realOperands op),
    onlineStep P n m b T η G dec S ω (supplyRealParameter r x s) =
      supplyRealParameter r x (onlineStep P n m b T η G dec S ω s)) ∧
  (∀ (K : ℕ),
    (sampledRefreshProgram K)[126]? = some (.core (.realConst 61 ((10000*K : ℕ) : ℚ))) ∧
    (sampledRefreshProgram K)[316]? = some (.core (.realConst 144 ((10000*K : ℕ) : ℚ)))) ∧
  (∀ (K : ℕ),
    ((sampledRefreshProgram 0).set 126 (.core (.realConst 61 ((10000*K : ℕ) : ℚ)))).set 316
      (.core (.realConst 144 ((10000*K : ℕ) : ℚ))) = sampledRefreshProgram K) ∧
  (∀ (K coefficient zero n m b T : ℕ) (η : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (scale : s.machine.rr coefficient = (10000*K : ℕ)) (hzero : s.machine.rr zero = 0),
    onlineStep (configurableAdditiveProgram coefficient zero) n m b T η G dec S ω s =
      onlineStep (sampledRefreshProgram K) n m b T η G dec S ω s) ∧
  (∀ (K n m b T : ℕ) (η : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (ticks : ℕ),
    let supply := supplyRealParameter 2000 (10000*K : ℕ) ∘ supplyRealParameter 2001 0
    let configured := onlineStep (configurableAdditiveProgram 2000 2001) n m b T η G dec S ω
    let sampled := onlineStep (sampledRefreshProgram K) n m b T η G dec S ω
    configured^[ticks] (supply s) = supply (sampled^[ticks] s)) ∧
  (∀ (strength pc : ℕ),
    (configurableAdditiveProgram 2000 2001)[pc]? = some .yield ↔ (sampledRefreshProgram strength)[pc]? = some .yield) :=
  ⟨@samplingStrengthCode_correct,
    @onlineStep_unusedRealParameter,
    @sampledStrength_locations,
    @sampledStrength_replace,
    @configurableAdditive_step,
    @configurableAdditive_run,
    @configurableAdditive_yield_iff⟩

#print axioms solution
