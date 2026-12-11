-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.ram_initial_bases
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T21:47:16.918671+00:00
-- url     : https://prove2.me/submissions/c1f3823b-a496-42dd-8187-883ec7dacf3d

import Definitions.hex_5a.hex_33.Def_AdaptiveRefresh_Main_RAMSampledGraphState
open VehicleRoutingSurvey.Routing
namespace AdaptiveRefresh.Main.RAMImplementation.InitialBases
def arithmeticAt (offset : ℕ) (s : ArithmeticState) : ArithmeticState :=
  {s with pc := offset + s.pc}

private theorem placed_get (beforeCode suffix : OnlineProgram)
    (code : List ArithmeticInstruction) (i : ℕ) (hi : i < code.length) :
    (placedOnlineBlock beforeCode code suffix)[beforeCode.length + i]? =
      some (.core (relocateArithmetic beforeCode.length code[i])) := by
  unfold placedOnlineBlock
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    show beforeCode.length + i - beforeCode.length = i by omega]
  rw [List.getElem?_append_left (show i < (code.map _).length by simpa using hi), List.getElem?_map,
    List.getElem?_eq_getElem hi]
  rfl

private theorem placed_online_step (beforeCode suffix : OnlineProgram)
    (code : List ArithmeticInstruction) (n m b T : ℕ) (η : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (a : ArithmeticState)
    (hi : a.pc < code.length) (hh : a.halted = false) (hd : s.done = false) :
    onlineStep (placedOnlineBlock beforeCode code suffix) n m b T η G dec S ω
      {s with machine := arithmeticAt beforeCode.length a} =
      {s with machine := arithmeticAt beforeCode.length (arithmeticStep code a), work := s.work + 1} := by
  have hcode := placed_get beforeCode suffix code a.pc hi
  have hc := List.getElem?_eq_getElem (l := code) hi
  cases h : code[a.pc] <;>
    simp [onlineStep, arithmeticStep, arithmeticAt, relocateArithmetic, hd, hh, hcode, hc, h, Nat.add_assoc]
  all_goals split <;> rfl

/-- A completed arithmetic trace can execute inside any online program with
the block placed at the chosen instruction address. This charges its exact
instruction count and preserves the non-machine fields. -/
theorem placed_online_iterate (beforeCode suffix : OnlineProgram) (code : List ArithmeticInstruction)
    (n m b T k : ℕ) (η : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (a : ArithmeticState) (hd : s.done = false)
    (hrunning : ((arithmeticStep code)^[k] a).halted = false) :
    (onlineStep (placedOnlineBlock beforeCode code suffix) n m b T η G dec S ω)^[k]
      {s with machine := arithmeticAt beforeCode.length a} =
      {s with
        machine := arithmeticAt beforeCode.length ((arithmeticStep code)^[k] a)
        work := s.work + k} := by
  induction k with
  | zero => simp
  | succ k ih =>
    let v := (arithmeticStep code)^[k] a
    have ht : (arithmeticStep code) (v) = (arithmeticStep code)^[k+1] a :=
      (Function.iterate_succ_apply' _ _ _).symm
    have hz : (arithmeticStep code v).halted = false := by rw [ht]; exact hrunning
    have hv : v.halted = false := by
      cases h : v.halted with
      | false => rfl
      | true => simp [arithmeticStep, h] at hz
    have hfit : v.pc < code.length := by
      by_contra h
      have hget : code[v.pc]? = none := List.getElem?_eq_none (by omega)
      simp [arithmeticStep, hv, hget] at hz
    rw [Function.iterate_succ_apply', ih hv]
    have hstep := placed_online_step beforeCode suffix code n m b T η G dec S ω
      {s with work := s.work + k} v hfit hv hd
    simpa only [v, Nat.add_assoc, Function.iterate_succ_apply'] using hstep

theorem sampledInitKernel_length : sampledInitKernel.length = 43 := by
  simp [sampledInitKernel, initReadNMLCode, initBasesArith, initReadEdgeCode, initLoopStoreArith]

private lemma get_readNML (tail : OnlineProgram) (i : ℕ) (hi : i < 6) :
    (sampledInitKernel ++ tail)[i]? =
      some (initReadNMLCode[i]'(by simp [initReadNMLCode]; omega)) := by
  rw [List.getElem?_append_left (by simp [sampledInitKernel_length]; omega)]
  simp only [sampledInitKernel, List.append_assoc]
  rw [List.getElem?_append_left (by simp [initReadNMLCode]; omega), List.getElem?_eq_getElem]

private lemma step_inputNat {P : OnlineProgram} {n m b T : ℕ} {η : ℝ} {G : Graph}
    {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState} {k d a : ℕ}
    (hd : s.done = false) (hh : s.machine.halted = false) (hpc : s.machine.pc = k)
    (hget : P[k]? = some (.inputNat d a)) :
    onlineStep P n m b T η G dec S ω s =
      {s with
        machine := {s.machine with
          pc := k + 1
          nr := Function.update s.machine.nr d ((initialNatInput n m G)[s.machine.nr a]?.getD 0)}
        work := s.work + 1} := by
  simp [onlineStep, hd, hh, hpc, hget]

private lemma step_natConst {P : OnlineProgram} {n m b T : ℕ} {η : ℝ} {G : Graph}
    {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState} {k d v : ℕ}
    (hd : s.done = false) (hh : s.machine.halted = false) (hpc : s.machine.pc = k)
    (hget : P[k]? = some (.core (.natConst d v))) :
    onlineStep P n m b T η G dec S ω s =
      {s with
        machine := {s.machine with pc := k + 1, nr := Function.update s.machine.nr d v}
        work := s.work + 1} := by
  simp [onlineStep, arithmeticStep, hd, hh, hpc, hget]

private theorem initReadNML_run (tail : OnlineProgram) (n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hpc : s.machine.pc = 0) (hh : s.machine.halted = false) (hd : s.done = false) :
    ∃ s1, (onlineStep (sampledInitKernel ++ tail) n m 0 T η G true S ω)^[6] s = s1 ∧
      s1.machine.pc = 6 ∧ s1.machine.halted = false ∧ s1.done = false ∧
      s1.work = s.work + 6 ∧ s1.history = s.history ∧ s1.G = s.G ∧
      s1.outputs = s.outputs ∧ s1.message = s.message ∧
      s1.machine.nm = s.machine.nm ∧ s1.machine.rm = s.machine.rm ∧
      s1.machine.rr = s.machine.rr ∧
      s1.machine.nr 0 = s.machine.nr 0 ∧ s1.machine.nr 11 = 1 ∧
      s1.machine.nr 100 = n ∧ s1.machine.nr 111 = m ∧ s1.machine.nr 112 = G.length := by
  let f := onlineStep (sampledInitKernel ++ tail) n m 0 T η G true S ω
  have h0_in : (initialNatInput n m G)[0]?.getD 0 = n := by simp [initialNatInput]
  have h1_in : (initialNatInput n m G)[1]?.getD 0 = m := by simp [initialNatInput]
  have h2_in : (initialNatInput n m G)[2]?.getD 0 = G.length := by simp [initialNatInput]
  refine ⟨_, rfl, ?_⟩
  have hrun : f^[6] s =
      {s with
        machine := {s.machine with
          pc := 6
          nr := Function.update (Function.update (Function.update (Function.update
            (Function.update (Function.update s.machine.nr 10 0) 11 1) 12 2)
            100 n) 111 m) 112 G.length}
        work := s.work + 6} := by
    simp only [f]
    rw [Function.iterate_succ_apply, step_natConst hd hh hpc
      (by simpa [initReadNMLCode] using get_readNML tail 0 (by omega))]
    simp only [Nat.zero_add, Nat.reduceAdd, Function.update_apply]
    rw [Function.iterate_succ_apply, step_natConst _ _ rfl
      (by simpa [initReadNMLCode] using get_readNML tail 1 (by omega))]
    on_goal 2 => exact hd
    on_goal 2 => exact hh
    simp only [Nat.reduceAdd, Function.update_apply]
    rw [Function.iterate_succ_apply, step_natConst _ _ rfl
      (by simpa [initReadNMLCode] using get_readNML tail 2 (by omega))]
    on_goal 2 => exact hd
    on_goal 2 => exact hh
    simp only [Nat.reduceAdd, Function.update_apply]
    rw [Function.iterate_succ_apply, step_inputNat _ _ rfl
      (by simpa [initReadNMLCode] using get_readNML tail 3 (by omega))]
    on_goal 2 => exact hd
    on_goal 2 => exact hh
    simp only [Nat.reduceAdd, Function.update_apply, h0_in]
    rw [Function.iterate_succ_apply, step_inputNat _ _ rfl
      (by simpa [initReadNMLCode] using get_readNML tail 4 (by omega))]
    on_goal 2 => exact hd
    on_goal 2 => exact hh
    simp only [Nat.reduceAdd, Function.update_apply, h1_in]
    rw [Function.iterate_one, step_inputNat _ _ rfl
      (by simpa [initReadNMLCode] using get_readNML tail 5 (by omega))]
    on_goal 2 => exact hd
    on_goal 2 => exact hh
    simp [Function.update_apply, h0_in, h1_in, h2_in, Nat.add_assoc]
  change (f^[6] s).machine.pc = 6 ∧ _
  rw [hrun]
  refine ⟨rfl, hh, hd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Function.update_apply]

private theorem initBasesArith_correct (n m len : ℕ) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false)
    (h11 : s.nr 11 = 1) (h100 : s.nr 100 = n) (h111 : s.nr 111 = m) (h112 : s.nr 112 = len) :
    ∃ s1, (arithmeticStep initBasesArith)^[16] s = s1 ∧
      s1.pc = 16 ∧ s1.halted = false ∧ s1.nm = s.nm ∧ s1.rm = s.rm ∧ s1.rr = s.rr ∧
      s1.nr 0 = s.nr 0 ∧ s1.nr 11 = 1 ∧ s1.nr 13 = 0 ∧ s1.nr 14 = 3 ∧
      s1.nr 100 = n ∧ s1.nr 111 = m ∧ s1.nr 112 = len ∧
      SampledBaseRegs (canonicalSampledBases n m) s1.nr := by
  refine ⟨_, rfl, ?_⟩
  have h1 : m + m + 1 = 2 * m + 1 := by omega
  have h2 : m + m + m + 1 = 3 * m + 1 := by omega
  have h3 : 3 * m + 1 + m = 4 * m + 1 := by omega
  have h4 : 4 * m + 1 + m = 5 * m + 1 := by omega
  have h5 : 5 * m + 1 + n + n = 5 * m + 1 + 2 * n := by omega
  have h6 : 5 * m + 1 + 2 * n + (2 * m + 1) = 7 * m + 2 + 2 * n := by omega
  have h7 : 7 * m + 2 + 2 * n + (2 * m + 1) = 9 * m + 3 + 2 * n := by omega
  have h8 : 9 * m + 3 + 2 * n + m = 10 * m + 3 + 2 * n := by omega
  have h9 : 10 * m + 3 + 2 * n + m = 11 * m + 3 + 2 * n := by omega
  have h10 : 11 * m + 3 + 2 * n + m = 12 * m + 3 + 2 * n := by omega
  have hrun : (arithmeticStep initBasesArith)^[16] s =
      {s with
        pc := 16
        nr := Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update s.nr 13 (m + m)) 13 (m + m + m)) 101 (3 * m + 1)) 102 (4 * m + 1))
          103 (5 * m + 1)) 104 (5 * m + 1 + n)) 105 (5 * m + 1 + 2 * n)) 14 (m + m))
          14 (2 * m + 1)) 106 (7 * m + 2 + 2 * n)) 107 (9 * m + 3 + 2 * n))
          108 (10 * m + 3 + 2 * n)) 109 (11 * m + 3 + 2 * n)) 110 (12 * m + 3 + 2 * n))
          13 0) 14 3} := by
    simp [Function.iterate_succ_apply', arithmeticStep, initBasesArith, hpc, hh, h11, h100,
      h111, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  rw [hrun]
  refine ⟨rfl, hh, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp [Function.update_apply, canonicalSampledBases, h11, h100, h111, h112]


end AdaptiveRefresh.Main.RAMImplementation.InitialBases
open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation AdaptiveRefresh.Main.RAMImplementation.InitialBases
theorem solution (tail : OnlineProgram) (n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hpc : s.machine.pc = 0) (hh : s.machine.halted = false) (hd : s.done = false) :
    ∃ s2, (onlineStep (sampledInitKernel ++ tail) n m 0 T η G true S ω)^[22] s = s2 ∧
      s2.machine.pc = 22 ∧ s2.machine.halted = false ∧ s2.done = false ∧
      s2.work = s.work + 22 ∧ s2.history = s.history ∧ s2.G = s.G ∧
      s2.outputs = s.outputs ∧ s2.message = s.message ∧
      s2.machine.nm = s.machine.nm ∧ s2.machine.rm = s.machine.rm ∧
      s2.machine.rr = s.machine.rr ∧
      s2.machine.nr 0 = s.machine.nr 0 ∧ s2.machine.nr 11 = 1 ∧
      s2.machine.nr 13 = 0 ∧ s2.machine.nr 14 = 3 ∧
      s2.machine.nr 100 = n ∧ s2.machine.nr 111 = m ∧ s2.machine.nr 112 = G.length ∧
      SampledBaseRegs (canonicalSampledBases n m) s2.machine.nr := by
  obtain ⟨s1, hs1, hpc1, hh1, hd1, hw1, hhist1, hG1, hout1, hmsg1, hnm1, hrm1, hrr1,
      h0_1, h11_1, h100_1, h111_1, h112_1⟩ :=
    initReadNML_run tail n m T η G S ω s hpc hh hd
  let a : ArithmeticState := {s1.machine with pc := 0}
  obtain ⟨a1, ha1, hpca, hha, hnma, hrma, hrra, h0_a, h11_a, h13_a, h14_a,
      h100_a, h111_a, h112_a, hb_a⟩ :=
    initBasesArith_correct n m G.length a rfl hh1 h11_1 h100_1 h111_1 h112_1
  have hplaced : sampledInitKernel ++ tail = placedOnlineBlock initReadNMLCode initBasesArith
      ([.core (.natBranch 112 13 43 23)] ++ initReadEdgeCode ++
       initLoopStoreArith.map (OnlineInstruction.core ∘ relocateArithmetic 29) ++
       [.core (.jump 22)] ++ tail) := by
    simp [sampledInitKernel, placedOnlineBlock, initReadNMLCode, List.append_assoc]
  have hmach1 : s1.machine = arithmeticAt initReadNMLCode.length a := by
    have hlen : initReadNMLCode.length = 6 := rfl
    rw [hlen]
    rcases hm1 : s1.machine with ⟨pc1, nr1, rr1, nm1, rm1, halted1⟩
    simp only [arithmeticAt, a, hm1] at hpc1 ⊢
    simp [hpc1]
  have hs1_eq : {s1 with machine := arithmeticAt initReadNMLCode.length a} = s1 := by
    rw [← hmach1]
  have hrun2 : (onlineStep (sampledInitKernel ++ tail) n m 0 T η G true S ω)^[16] s1 =
      {s1 with machine := arithmeticAt 6 a1, work := s1.work + 16} := by
    have hlen : initReadNMLCode.length = 6 := rfl
    have hstep := placed_online_iterate initReadNMLCode
      ([OnlineInstruction.core (.natBranch 112 13 43 23)] ++ initReadEdgeCode ++
        initLoopStoreArith.map (OnlineInstruction.core ∘ relocateArithmetic 29) ++
        [OnlineInstruction.core (.jump 22)] ++ tail)
      initBasesArith n m 0 T 16 η G true S ω s1 a hd1 (ha1 ▸ hha)
    rw [← hplaced, hs1_eq, hlen, ha1] at hstep
    exact hstep
  refine ⟨{s1 with machine := arithmeticAt 6 a1, work := s1.work + 16}, ?_,
    by simp [arithmeticAt, hpca], hha, hd1, by dsimp; omega, hhist1, hG1, hout1, hmsg1,
    hnma.trans hnm1, hrma.trans hrm1, hrra.trans hrr1, h0_a.trans h0_1, h11_a, h13_a, h14_a,
    h100_a, h111_a, h112_a, hb_a⟩
  rw [show (22 : ℕ) = 16 + 6 by rfl, Function.iterate_add_apply, hs1, hrun2]
