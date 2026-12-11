-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.ram_init_header
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:02:42.561253+00:00
-- url     : https://prove2.me/submissions/0d22b27e-90e3-40c8-836b-b45c6d0d3ff7

import Theorems.hex_92.hex_76.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_initial_bases
import Theorems.hex_dc.hex_47.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_initial_edge
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main.RAMImplementation.OnlinePlacement
namespace AdaptiveRefresh.Main.RAMImplementation.InitHeader
private def headerTail (K : ℕ) (tail : OnlineProgram) : OnlineProgram :=
  [.core (.jump 55),.core (.jump 142)] ++
    (degreeRateDispatch K).map (OnlineInstruction.core ∘ relocateArithmetic 55) ++ tail

theorem sampledInitKernel_length : sampledInitKernel.length = 43 := by
  simp [sampledInitKernel, initReadNMLCode, initBasesArith, initReadEdgeCode, initLoopStoreArith]

private theorem headerLayout (K : ℕ) (tail : OnlineProgram) :
    initEntry (headerTail K tail) = initDispatchProgram K tail := by
  simp [initDispatchProgram,placedOnlineBlock,initDispatchPrefix,initEntry,headerTail,
    sampledInitKernel_length,show initInputHeader.length = 10 from rfl,List.append_assoc]

def arithmeticAt (offset : ℕ) (s : ArithmeticState) : ArithmeticState :=
  {s with pc := offset + s.pc}

private def shifted (off : ℕ) (s : InteractionState) : InteractionState := {s with machine := arithmeticAt off s.machine}

private def onlineToCore : OnlineInstruction → ArithmeticInstruction
  | .core i => i
  | _ => .halt

private theorem relocateOnline_toCore (off : ℕ) (ins : OnlineInstruction) :
    onlineToCore (relocateOnline off ins) = relocateArithmetic off (onlineToCore ins) := by
  cases ins <;> simp [relocateOnline, onlineToCore, relocateArithmetic]

private theorem map_relocateOnline_toCore (off : ℕ) (l : OnlineProgram) :
    (l.map (relocateOnline off)).map onlineToCore =
      (l.map onlineToCore).map (relocateArithmetic off) := by
  simp only [List.map_map, Function.comp_def, relocateOnline_toCore]

private theorem arithStep_at_relocated (beforeCore : List ArithmeticInstruction)
    (sub : List ArithmeticInstruction) (suffixCore : List ArithmeticInstruction)
    (q : ArithmeticState) (hq : q.pc < sub.length) (hh : q.halted = false) :
    let full := beforeCore ++ sub.map (relocateArithmetic beforeCore.length) ++ suffixCore
    let q1 := arithmeticStep sub q
    arithmeticStep full (arithmeticAt beforeCore.length q) =
      arithmeticAt beforeCore.length q1 := by
  intro full q1
  have hgetSub : sub[q.pc]? = some sub[q.pc] := List.getElem?_eq_getElem hq
  have hgetFull : full[beforeCore.length + q.pc]? =
      some (relocateArithmetic beforeCore.length sub[q.pc]) := by
    dsimp [full]
    rw [List.append_assoc, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simp [hq]),
      List.getElem?_map, hgetSub]
    rfl
  cases hIns : sub[q.pc] <;>
    simp [q1, arithmeticStep, arithmeticAt, hh, hgetSub, hgetFull, hIns, relocateArithmetic]
  all_goals (try split) <;> try simp [Nat.add_assoc]

theorem placedOnlineProg_step (beforeCode sub suffix : OnlineProgram)
    (n m bk T : ℕ) (η : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (hd : s.done = false) (hh : s.machine.halted = false)
    (hpc : s.machine.pc < sub.length) :
    let full := beforeCode ++ sub.map (relocateOnline beforeCode.length) ++ suffix
    let s1 := onlineStep sub n m bk T η G dec S ω s
    onlineStep full n m bk T η G dec S ω
      {s with machine := arithmeticAt beforeCode.length s.machine} =
      {s1 with machine := arithmeticAt beforeCode.length s1.machine} := by
  intro full s1
  have hgetSub : sub[s.machine.pc]? = some sub[s.machine.pc] := List.getElem?_eq_getElem hpc
  have hgetFull : full[beforeCode.length + s.machine.pc]? =
      some (relocateOnline beforeCode.length sub[s.machine.pc]) := by
    dsimp [full]
    rw [List.append_assoc, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simp [hpc]),
      List.getElem?_map, hgetSub]
    rfl
  have hguard1 : ¬ (s.done = true ∨ (arithmeticAt beforeCode.length s.machine).halted = true) := by
    simp [arithmeticAt, hd, hh]
  have hguard2 : ¬ (s.done = true ∨ s.machine.halted = true) := by
    simp [hd, hh]
  cases hIns : sub[s.machine.pc] with
  | core op =>
    have hcoreFull : full.map onlineToCore =
        beforeCode.map onlineToCore ++
          (sub.map onlineToCore).map (relocateArithmetic (beforeCode.map onlineToCore).length) ++
          suffix.map onlineToCore := by
      rw [show full = beforeCode ++ sub.map (relocateOnline beforeCode.length) ++ suffix from rfl]
      rw [List.map_append, List.map_append, map_relocateOnline_toCore, List.length_map]
    have har := arithStep_at_relocated (beforeCode.map onlineToCore) (sub.map onlineToCore)
      (suffix.map onlineToCore) s.machine (by simpa using hpc) hh
    dsimp only at har
    rw [← hcoreFull, List.length_map] at har
    have hfull_eq : (full.map fun ins => match ins with | .core o => o | _ => .halt) =
        full.map onlineToCore := rfl
    have hsub_eq : (sub.map fun ins => match ins with | .core o => o | _ => .halt) =
        sub.map onlineToCore := rfl
    simp only [s1, onlineStep]
    rw [if_neg hguard1, if_neg hguard2]
    simp only [arithmeticAt, hgetSub, hgetFull, hIns, relocateOnline, hfull_eq, hsub_eq]
    exact congrArg (fun m => {s with machine := m, work := s.work + 1}) har
  | inputNat d a =>
    simp only [s1, onlineStep]; rw [if_neg hguard1, if_neg hguard2]
    simp [arithmeticAt, hgetSub, hgetFull, hIns, relocateOnline, Nat.add_assoc]
  | inputReal d a =>
    simp only [s1, onlineStep]; rw [if_neg hguard1, if_neg hguard2]
    simp [arithmeticAt, hgetSub, hgetFull, hIns, relocateOnline, Nat.add_assoc]
  | updateNat d a =>
    simp only [s1, onlineStep]; rw [if_neg hguard1, if_neg hguard2]
    simp [arithmeticAt, hgetSub, hgetFull, hIns, relocateOnline, Nat.add_assoc]
  | updateReal d a =>
    simp only [s1, onlineStep]; rw [if_neg hguard1, if_neg hguard2]
    simp [arithmeticAt, hgetSub, hgetFull, hIns, relocateOnline, Nat.add_assoc]
  | uniform d =>
    simp only [s1, onlineStep]; rw [if_neg hguard1, if_neg hguard2]
    simp [arithmeticAt, hgetSub, hgetFull, hIns, relocateOnline, Nat.add_assoc]
  | yield =>
    have hro : readOutput (arithmeticAt beforeCode.length s.machine) = readOutput s.machine := rfl
    simp only [s1, onlineStep]
    rw [if_neg hguard1, if_neg hguard2]
    simp only [arithmeticAt, hgetSub, hgetFull, hIns, relocateOnline, readOutput, List.length_append,
      List.length_singleton]
    by_cases hT : T ≤ s.outputs.length
    · have hT' : T + 1 ≤ s.outputs.length + 1 := by omega
      simp [hT', arithmeticAt, Nat.add_assoc]
    · have hT' : ¬ T + 1 ≤ s.outputs.length + 1 := by omega
      simp only [hT', ↓reduceIte]
      cases hdel : deliver n m bk dec s.G _ <;> simp [arithmeticAt, Nat.add_assoc]

 /-- Relocating an online program preserves its whole trace, including the
histories passed to the strategy at yields. The caller supplies the executable
PC range up to the stopping time. -/
theorem iterate (beforeCode sub suffix : OnlineProgram)
    (n m bk T k : ℕ) (η : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState)
    (hfit : ∀ j < k, let v := (onlineStep sub n m bk T η G dec S ω)^[j] s
      v.done = false → v.machine.halted = false → v.machine.pc < sub.length) :
    let full := beforeCode ++ sub.map (relocateOnline beforeCode.length) ++ suffix
    let v := (onlineStep sub n m bk T η G dec S ω)^[k] s
    (onlineStep full n m bk T η G dec S ω)^[k]
        {s with machine := arithmeticAt beforeCode.length s.machine} =
      {v with machine := arithmeticAt beforeCode.length v.machine} := by
  dsimp only
  induction k with
  | zero => rfl
  | succ k ih =>
    let v := (onlineStep sub n m bk T η G dec S ω)^[k] s
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih (fun j hj => hfit j (by omega))]
    change onlineStep _ n m bk T η G dec S ω (shifted beforeCode.length v) = shifted beforeCode.length (onlineStep sub n m bk T η G dec S ω v)
    by_cases hd : v.done = false
    · by_cases hh : v.machine.halted = false
      · exact placedOnlineProg_step beforeCode sub suffix n m bk T η G dec S ω v hd hh
          (hfit k (by omega) hd hh)
      · have ht : v.machine.halted = true := by simpa using hh
        unfold shifted
        simp [onlineStep, arithmeticAt, ht]
    · have ht : v.done = true := by simpa using hd
      unfold shifted
      simp [onlineStep, arithmeticAt, ht]

/-- A successful block execution supplies its own PC range proof. Fetching
past the block would halt the machine, and every later step would preserve it. -/
theorem iterate_of_running (beforeCode sub suffix : OnlineProgram)
    (n m bk T k : ℕ) (η : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState)
    (hrun : ((onlineStep sub n m bk T η G dec S ω)^[k] s).machine.halted = false) :
    let full := beforeCode ++ sub.map (relocateOnline beforeCode.length) ++ suffix
    let v := (onlineStep sub n m bk T η G dec S ω)^[k] s
    (onlineStep full n m bk T η G dec S ω)^[k]
        {s with machine := arithmeticAt beforeCode.length s.machine} =
      {v with machine := arithmeticAt beforeCode.length v.machine} := by
  apply iterate
  intro j hj
  let step := onlineStep sub n m bk T η G dec S ω
  let v := step^[j] s
  change v.done = false → v.machine.halted = false → v.machine.pc < sub.length
  intro hd hh
  by_contra hpc
  have he := List.getElem?_eq_none (l := sub) (i := v.machine.pc) (by omega)
  have hstop : (step v).machine.halted = true := by simp [step,onlineStep,hd,hh,he]
  have hfreeze : step (step v) = step v := by
    change onlineStep sub n m bk T η G dec S ω (step v) = step v
    simp [onlineStep,hstop]
  have hfrozen : ∀ l : ℕ, step^[l] (step v) = step v := by
    intro l
    induction l with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply',ih,hfreeze]
  have hfinal : step^[k] s = step v := by
    rw [show k = (k-(j+1))+(j+1) by omega,Function.iterate_add_apply,
      Function.iterate_succ_apply']
    exact hfrozen _
  change (step^[k] s).machine.halted = false at hrun
  rw [hfinal,hstop] at hrun
  contradiction

theorem canonicalSampledBases_disjoint (n m : ℕ) :
    DisjointSampledBases (canonicalSampledBases n m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [canonicalSampledBases] <;> omega

private lemma get_branch22 (tail : OnlineProgram) :
    (sampledInitKernel ++ tail)[22]? = some (.core (.natBranch 112 13 43 23)) := by
  rw [List.getElem?_append_left (by simp [sampledInitKernel_length])]
  simp [sampledInitKernel, initReadNMLCode, initBasesArith, List.getElem?_append_right]

private lemma step_natBranch_le {P : OnlineProgram} {n m b T : ℕ} {η : ℝ} {G : Graph}
    {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState} {k x y yes no : ℕ}
    (hd : s.done = false) (hh : s.machine.halted = false) (hpc : s.machine.pc = k)
    (hget : P[k]? = some (.core (.natBranch x y yes no)))
    (hle : s.machine.nr x ≤ s.machine.nr y) :
    onlineStep P n m b T η G dec S ω s =
      {s with machine := {s.machine with pc := yes}, work := s.work + 1} := by
  simp [onlineStep, arithmeticStep, hd, hh, hpc, hget, hle]

private lemma sampledInitLoop_run_from (tail : OnlineProgram) (n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (hm : G.length ≤ m) :
    ∀ rem idx (s : InteractionState),
      idx + rem = G.length →
      s.machine.pc = 22 → s.machine.halted = false → s.done = false →
      s.machine.nr 0 = 0 → s.machine.nr 11 = 1 →
      s.machine.nr 13 = idx → s.machine.nr 14 = 3 + 3 * idx →
      s.machine.nr 112 = G.length →
      SampledBaseRegs (canonicalSampledBases n m) s.machine.nr →
      (∀ addr < (canonicalSampledBases n m).edgeIdBase, s.machine.nm addr = 0) →
      (∀ j (hj : j < G.length), j < idx →
        let b := canonicalSampledBases n m
        s.machine.nm (b.edgeIdBase + j) = G[j].id ∧
        s.machine.nm (b.edgeUBase + j) = G[j].u ∧
        s.machine.nm (b.edgeVBase + j) = G[j].v ∧
        s.machine.nm (b.halfEdgeIdxBase + (2 * j + 1)) = j ∧
        s.machine.nm (b.halfEdgeIdxBase + (2 * j + 2)) = j) →
      (∀ addr, (canonicalSampledBases n m).halfEdgeIdxBase + (2 * m + 1) ≤ addr → s.machine.nm addr = 0) →
      let steps := 21 * rem + 1
      ∃ s', (onlineStep (sampledInitKernel ++ tail) n m 0 T η G true S ω)^[steps] s = s' ∧
        let b := canonicalSampledBases n m
        s'.machine.pc = 43 ∧ s'.machine.halted = false ∧ s'.done = false ∧
          s'.work = s.work + steps ∧ s'.history = s.history ∧ s'.G = s.G ∧
          s'.outputs = s.outputs ∧ s'.message = s.message ∧
          s'.machine.rm = s.machine.rm ∧ s'.machine.rr = s.machine.rr ∧
          s'.machine.nr 0 = 0 ∧
          SampledBaseRegs b s'.machine.nr ∧
          (∀ addr < b.edgeIdBase, s'.machine.nm addr = 0) ∧
          (∀ j (hj : j < G.length),
            s'.machine.nm (b.edgeIdBase + j) = G[j].id ∧
            s'.machine.nm (b.edgeUBase + j) = G[j].u ∧
            s'.machine.nm (b.edgeVBase + j) = G[j].v ∧
            s'.machine.nm (b.halfEdgeIdxBase + (2 * j + 1)) = j ∧
            s'.machine.nm (b.halfEdgeIdxBase + (2 * j + 2)) = j) ∧
          (∀ addr, b.halfEdgeIdxBase + (2 * m + 1) ≤ addr → s'.machine.nm addr = 0) := by
  intro rem
  induction rem with
  | zero =>
    intro idx s hsum hpc hh hd h0 h11 h13 h14 h112 hb hbelow htab habove
    dsimp only
    have hidx_eq : idx = G.length := by omega
    refine ⟨_, rfl, ?_⟩
    rw [show 21 * 0 + 1 = 1 by rfl, Function.iterate_one,
      step_natBranch_le hd hh hpc (get_branch22 tail) (by rw [h13, h112, hidx_eq])]
    refine ⟨rfl, hh, hd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h0, hb, hbelow, ?_, habove⟩
    intro j hj
    exact htab j hj (by omega)
  | succ rem ih =>
    intro idx s hsum hpc hh hd h0 h11 h13 h14 h112 hb hbelow htab habove
    dsimp only
    have hidx_lt : idx < G.length := by omega
    obtain ⟨s1, hs1, hpc1, hh1, hd1, hw1, hhist1, hG1, hout1, hmsg1, hrm1, hrr1, h0_1, h11_1,
        h13_1, h14_1, h112_1, hb1, hnm1⟩ :=
      ram_initial_edge tail n m T η G S ω s idx hidx_lt hpc hh hd h0 h11 h13 h14 h112 hb
    have hdisj := canonicalSampledBases_disjoint n m
    have hd_u := hdisj.hedgeU
    have hd_v := hdisj.hedgeV
    have hd_h := hdisj.hhalfIdx
    have hm_eq : (canonicalSampledBases n m).m = m := rfl
    have hidx_m : idx < m := by omega
    have hbelow1 : ∀ addr < (canonicalSampledBases n m).edgeIdBase, s1.machine.nm addr = 0 := by
      intro addr ha
      rw [hnm1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact hbelow addr ha
    have htab1 : ∀ j (hj : j < G.length), j < idx + 1 →
        let b := canonicalSampledBases n m
        s1.machine.nm (b.edgeIdBase + j) = G[j].id ∧
        s1.machine.nm (b.edgeUBase + j) = G[j].u ∧
        s1.machine.nm (b.edgeVBase + j) = G[j].v ∧
        s1.machine.nm (b.halfEdgeIdxBase + (2 * j + 1)) = j ∧
        s1.machine.nm (b.halfEdgeIdxBase + (2 * j + 2)) = j := by
      intro j hjG hj
      have hj_m : j < m := by omega
      by_cases hji : j = idx
      · subst hji
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hnm1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
        · rw [hnm1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_self]
        · rw [hnm1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_self]
        · rw [hnm1, Function.update_of_ne (by omega), Function.update_self]
        · rw [hnm1, Function.update_self]
      · have hj' : j < idx := by omega
        have ht := htab j hjG hj'
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hnm1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]; exact ht.1
        · rw [hnm1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]; exact ht.2.1
        · rw [hnm1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]; exact ht.2.2.1
        · rw [hnm1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]; exact ht.2.2.2.1
        · rw [hnm1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]; exact ht.2.2.2.2
    have habove1 : ∀ addr, (canonicalSampledBases n m).halfEdgeIdxBase + (2 * m + 1) ≤ addr →
        s1.machine.nm addr = 0 := by
      intro addr ha
      rw [hnm1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact habove addr ha
    obtain ⟨s2, hs2, hpc2, hh2, hd2, hw2, hhist2, hG2, hout2, hmsg2,
        hrm2, hrr2, h0_2, hb2, hbelow2, htab2, habove2⟩ :=
      ih (idx + 1) s1 (by omega) hpc1 hh1 hd1 h0_1 h11_1 h13_1 h14_1 h112_1
        hb1 hbelow1 htab1 habove1
    refine ⟨s2, ?_, hpc2, hh2, hd2, by rw [hw2, hw1]; omega, hhist2.trans hhist1, hG2.trans hG1,
      hout2.trans hout1, hmsg2.trans hmsg1, hrm2.trans hrm1, hrr2.trans hrr1, h0_2, hb2,
      hbelow2, htab2, habove2⟩
    rw [show 21 * (rem + 1) + 1 = (21 * rem + 1) + 21 by omega, Function.iterate_add_apply,
      hs1, hs2]

theorem sampledInitKernel_correct (tail : OnlineProgram) (n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (hg : ValidGraph n G) (hm : G.length ≤ m) :
    let s : InteractionState := {G := G}
    let P := sampledInitKernel ++ tail
    let b := canonicalSampledBases n m
    ∃ steps ≤ 35 + 25 * G.length,
      let s' := (onlineStep P n m 0 T η G true S ω)^[steps] s
      s'.machine.pc = 43 ∧ s'.machine.halted = false ∧ s'.done = false ∧
        s'.work = steps ∧ s'.history = ([], [], []) ∧ s'.G = G ∧
        s'.outputs = [] ∧ s'.message = ([], []) ∧
        s'.machine.rm = (fun _ => 0) ∧ s'.machine.rr = (fun _ => 0) ∧
        s'.machine.nr 0 = 0 ∧
        SampledBaseRegs b s'.machine.nr ∧
        SampledGraphInv b G [] (fun _ => []) (fun _ => 0) s'.machine.nm s'.machine.rm ∧
        (∀ addr, b.halfEdgeIdxBase + (2 * m + 1) ≤ addr → s'.machine.nm addr = 0) := by
  dsimp only
  let s : InteractionState := {G := G}
  obtain ⟨s1, hs1, hpc1, hh1, hd1, hw1, hhist1, hG1, hout1, hmsg1, hnm1, hrm1, hrr1, h0_1, h11_1,
      h13_1, h14_1, _, _, h112_1, hb1⟩ :=
    ram_initial_bases tail n m T η G S ω s rfl rfl rfl
  obtain ⟨s2, hs2, hpc2, hh2, hd2, hw2, hhist2, hG2, hout2, hmsg2,
      hrm2, hrr2, h0_2, hb2, hbelow2, htab2, habove2⟩ :=
    sampledInitLoop_run_from tail n m T η G S ω hm G.length 0 s1 (by omega)
      hpc1 hh1 hd1 h0_1 h11_1 h13_1 h14_1 h112_1 hb1
      (fun addr _ => by rw [hnm1]) (fun j _ hj => by omega) (fun addr _ => by rw [hnm1])
  refine ⟨21 * G.length + 1 + 22, by omega, ?_⟩
  have hcomp : (onlineStep (sampledInitKernel ++ tail) n m 0 T η G true S ω)^[21 * G.length + 1 + 22] s = s2 := by
    rw [Function.iterate_add_apply, hs1, hs2]
  rw [hcomp]
  have hs0 : s.work = 0 := rfl
  have hdisj := canonicalSampledBases_disjoint n m
  have hm_eq : (canonicalSampledBases n m).m = m := rfl
  refine ⟨hpc2, hh2, hd2, by rw [hw2, hw1, hs0]; omega,
    hhist2.trans hhist1, hG2.trans hG1,
    hout2.trans hout1, hmsg2.trans hmsg1, hrm2.trans hrm1, hrr2.trans hrr1, h0_2, hb2, ?_, habove2⟩
  refine ⟨hg, hm, List.nodup_nil, fun _ h => by simp at h, ?_, fun k hk => by simp at hk,
    fun k hk => by simp at hk, ?_, fun k hk => by simp at hk, htab2, ?_, ?_, ?_⟩
  · exact hbelow2 0 (by have := hdisj.hSlotIdx; have := hdisj.hhSlot1; have := hdisj.hdegH; have := hdisj.hheadH; have := hdisj.hnextH; have := hdisj.hprevH; have := hdisj.hedgeId; omega)
  · intro idx hi _
    exact hbelow2 _ (by have := hdisj.hdegH; have := hdisj.hheadH; have := hdisj.hnextH; have := hdisj.hprevH; have := hdisj.hedgeId; omega)
  · intro u hu
    exact hbelow2 _ (by have := hdisj.hheadH; have := hdisj.hnextH; have := hdisj.hprevH; have := hdisj.hedgeId; omega)
  · intro u hu
    refine ⟨List.nodup_nil, fun x hx => by simp at hx, ?_, fun x hx => by simp at hx, fun x hx => by simp at hx⟩
    exact hbelow2 _ (by have := hdisj.hnextH; have := hdisj.hprevH; have := hdisj.hedgeId; omega)
  · intro u hu h
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨idx, hi, _⟩
    simp at hi

theorem initInputHeader_correct (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (ω : ℕ → ℝ) (s : InteractionState) (b : SampledBases)
    (hpc : s.machine.pc = 0) (hh : s.machine.halted = false) (hd : s.done = false)
    (h0 : s.machine.nr 0 = 0) (hb : SampledBaseRegs b s.machine.nr) :
    let a := (onlineStep initInputHeader n m 0 T η G true S ω)^[10] s
    a.machine.pc = (if G.length = 0 then 11 else 10) ∧ a.machine.halted = false ∧
    a.machine.nr 100 = n ∧ a.machine.nr 111 = m ∧ a.machine.nr 112 = G.length ∧
    a.machine.nr 18 = b.halfEdgeIdxBase + (2*m+1) ∧ a.machine.nr 0 = 0 ∧
    a.machine.rr 45 = η ∧ SampledBaseRegs b a.machine.nr ∧
    a.machine.nm = s.machine.nm ∧ a.machine.rm = s.machine.rm ∧
    a.done = false ∧ a.work = s.work+10 ∧ a.history = s.history ∧ a.G = s.G ∧
    a.message = s.message ∧ a.outputs = s.outputs := by
  dsimp only
  simp [Function.iterate_succ_apply', onlineStep, initInputHeader, arithmeticStep,
    initialNatInput, initialRealInput, hpc,hh,hd,h0,hb.hhalfIdx,Nat.mul_two,two_mul,Nat.add_assoc]
  constructor <;> first | assumption | simpa [Function.update_apply] using hb.hSlotIdx |
    simpa [Function.update_apply] using hb.hhSlot1 |
    simpa [Function.update_apply] using hb.hdegH |
    simpa [Function.update_apply] using hb.hheadH |
    simpa [Function.update_apply] using hb.hnextH |
    simpa [Function.update_apply] using hb.hprevH |
    simpa [Function.update_apply] using hb.hedgeId |
    simpa [Function.update_apply] using hb.hedgeU |
    simpa [Function.update_apply] using hb.hedgeV |
    simpa [Function.update_apply] using hb.hhalfIdx

theorem initEntry_correct (tail : OnlineProgram) (n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (hg : ValidGraph n G) (hm : G.length ≤ m) :
    let b := canonicalSampledBases n m
    ∃ k ≤ 45+25*G.length,
      let a := interaction (initEntry tail) n m 0 T η G true S ω k
      a.machine.pc = (if G.length = 0 then 54 else 53) ∧ a.machine.halted = false ∧
      a.machine.nr 100 = n ∧ a.machine.nr 111 = m ∧ a.machine.nr 112 = G.length ∧
      a.machine.nr 18 = b.halfEdgeIdxBase+(2*m+1) ∧ a.machine.nr 0 = 0 ∧
      a.machine.rr 45 = η ∧ SampledBaseRegs b a.machine.nr ∧
      SampledGraphInv b G [] (fun _ => []) (fun _ => 0) a.machine.nm a.machine.rm ∧
      a.done = false ∧ a.work = k ∧ a.history = ([],[],[]) ∧ a.G = G ∧
      a.message = ([],[]) ∧ a.outputs = [] := by
  dsimp only
  let P := initEntry tail
  let step := onlineStep P n m 0 T η G true S ω
  let b := canonicalSampledBases n m
  obtain ⟨i,hi,h⟩ := sampledInitKernel_correct
    (initInputHeader.map (OnlinePlacement.relocateOnline 43) ++ tail) n m T η G S ω hg hm
  simp only [← List.append_assoc] at h
  let v := step^[i] {G := G}
  change v.machine.pc = 43 ∧ _ at h
  obtain ⟨hpc,hh,hd,hwork,hhist,hG,hout,hmsg,_,_,h0,hb,hinv,_⟩ := h
  let s := {v with machine := {v.machine with pc := 0}}
  have hvs : {s with machine := arithmeticAt sampledInitKernel.length s.machine} = v := by
    simp [s, arithmeticAt, sampledInitKernel_length, ← hpc]
  obtain ⟨hpc2,hh2,hn,hm',hlen,hscr,hzero,hη,hbase,hnm,hrm,hd2,hw,hhist2,hG2,hmsg2,hout2⟩ :=
    initInputHeader_correct n m T η G S ω s b rfl hh hd h0 hb
  have hp := iterate_of_running sampledInitKernel initInputHeader tail
    n m 0 T 10 η G true S ω s hh2
  dsimp only at hp
  rw [hvs,sampledInitKernel_length] at hp
  let z := (onlineStep initInputHeader n m 0 T η G true S ω)^[10] s
  change step^[10] v = {z with machine := arithmeticAt 43 z.machine} at hp
  refine ⟨10+i,by omega,?_⟩
  have heq : interaction (initEntry tail) n m 0 T η G true S ω (10+i) =
      {z with machine := arithmeticAt 43 z.machine} := by
    change step^[10+i] {G := G} = _
    rw [Function.iterate_add_apply]
    exact hp
  rw [heq]
  refine ⟨?_,hh2,hn,hm',hlen,hscr,hzero,hη,hbase,?_,hd2,?_,
    hhist2.trans hhist,hG2.trans hG,hmsg2.trans hmsg,hout2.trans hout⟩
  · change 43 + z.machine.pc = _
    change z.machine.pc = _ at hpc2
    rw [hpc2]
    split <;> rfl
  · change SampledGraphInv b G [] _ _ z.machine.nm z.machine.rm
    rw [show z.machine.nm = v.machine.nm from hnm,show z.machine.rm = v.machine.rm from hrm]
    exact hinv
  · change z.work = 10+i
    change z.work = v.work+10 at hw
    change v.work = i at hwork
    omega

end AdaptiveRefresh.Main.RAMImplementation.InitHeader
open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation AdaptiveRefresh.Main.RAMImplementation.InitHeader
/-- Run the input header and its selected jump from the actual initial
interaction state. The next block starts with all packed tables available. -/
theorem solution (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (ω : ℕ → ℝ) (tail : OnlineProgram) (hg : ValidGraph n G) (hm : G.length ≤ m) :
    ∃ k ≤ 46+25*G.length,
      let s := interaction (initDispatchProgram K tail) n m 0 T η G true S ω k
      InitDispatchState n m G s ∧ s.work = k ∧
        s.machine.pc = (if G.length = 0 then 142 else 55) ∧
        s.machine.nr 18 = (canonicalSampledBases n m).halfEdgeIdxBase+(2*m+1) ∧
        s.machine.rr 45 = η := by
  obtain ⟨i,hi,h⟩ := initEntry_correct (headerTail K tail) n m T η G S ω hg hm
  rw [headerLayout] at h
  let P := initDispatchProgram K tail
  let v := interaction P n m 0 T η G true S ω i
  change v.machine.pc = _ ∧ _ at h
  obtain ⟨hp,hh,hn,hm',hl,hsc,hz,he,hb,hg',hd,hw,hhi,hlive,hmsg,ho⟩ := h
  change v.machine.halted = false at hh
  change v.done = false at hd
  change v.work = i at hw
  let dest := if G.length = 0 then 142 else 55
  have get : P[v.machine.pc]? = some (.core (.jump dest)) := by
    rw [hp]
    by_cases hx : G.length = 0 <;> simp only [dest,hx,if_true,if_false] <;> rfl
  have step : onlineStep P n m 0 T η G true S ω v =
      {v with machine := {v.machine with pc := dest},work := v.work+1} := by
    simp [onlineStep,arithmeticStep,get,hh,hd]
  refine ⟨i+1,by omega,?_⟩
  dsimp only
  have last : interaction (initDispatchProgram K tail) n m 0 T η G true S ω (i+1) =
      onlineStep P n m 0 T η G true S ω v := Function.iterate_succ_apply' _ _ _
  rw [last,step]
  exact ⟨⟨hh,hd,hn,hm',hl,hz,hb,hg',hhi,hlive,hmsg,ho⟩,congrArg (·+1) hw,rfl,hsc,he⟩
