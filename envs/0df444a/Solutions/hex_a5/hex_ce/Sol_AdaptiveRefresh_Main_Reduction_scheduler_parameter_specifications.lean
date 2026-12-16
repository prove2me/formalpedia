-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_parameter_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-15T23:09:48.279828+00:00
-- url     : https://prove2.me/submissions/ec61cf6c-afc8-47e8-9fd7-7d408584228a

import Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications

set_option autoImplicit false
open VehicleRoutingSurvey.Routing
open private capacityLogFactor additiveScaleConstant from Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters

namespace AdaptiveRefresh.Main.Reduction

private theorem params_logCapacity_le_two_mul_bits : (∀ (m : ℕ),
    logCapacity m ≤ 2 * (capacityBits (max 2 m) : ℝ)) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.1

private theorem params_capacityBits_le_real_log : (∀ (m : ℕ),
    (capacityBits (max 2 m) : ℝ) ≤ 1 + Real.log (max 2 m : ℕ) / Real.log 2) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.1

theorem schedulerParametersCode_correct (C K m : ℕ) (ε : ℝ)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false)
    (hBits : s.rr 2 = capacityBits (max 2 m)) (hε : s.rr 0 = ε) :
    let t := (arithmeticStep (schedulerParametersCode C K))^[13] s
    t.pc = 13 ∧ t.halted = false ∧
      t.rr 6 = schedulerConductance K m ∧
      t.rr 7 = schedulerAccuracy C (schedulerConductance K m) ε ∧
      t.nm = s.nm ∧ t.rm = s.rm := by
  simp [Function.iterate_succ_apply', arithmeticStep, schedulerParametersCode,
    hpc, hh, hBits, hε, schedulerConductance, schedulerAccuracy]
  constructor <;> ring

theorem schedulerConductance_spec {K : ℝ} (hK : 0 < K) (m : ℕ) :
    0 < schedulerConductance K m ∧ schedulerConductance K m ≤ (K * logCapacity m ^ 4)⁻¹ := by
  have hLog : 0 < logCapacity m := by
    unfold logCapacity
    have hNonneg : 0 ≤ Real.log (max 2 m : ℕ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ max 2 m by omega))
    linarith
  have hBits := params_logCapacity_le_two_mul_bits m
  unfold schedulerConductance
  have hDenom : 0 < K * logCapacity m ^ 4 := by positivity
  have hLe := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLog.le hBits 4) hK.le
  exact ⟨inv_pos.mpr (hDenom.trans_le hLe), (inv_le_inv₀ (hDenom.trans_le hLe) hDenom).mpr hLe⟩

theorem schedulerAccuracy_spec {C φ ε : ℝ} (hC : 1 ≤ C) (hφ : 0 < φ) (hφ₁ : φ ≤ 1)
    (hε : 0 < ε) (hε₂ : ε < 1 / 2) :
    0 < schedulerAccuracy C φ ε ∧ schedulerAccuracy C φ ε < 1 / 2 := by
  have hC0 : 0 < C := by linarith
  have hDenom : 0 < 2 * C ^ 2 := by positivity
  have hPow : φ ^ 5 ≤ 1 := by simpa using pow_le_pow_left₀ hφ.le hφ₁ 5
  have hCap : 1 ≤ C ^ 2 := by simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hC 2
  unfold schedulerAccuracy
  refine ⟨by positivity, ?_⟩
  refine ((div_le_iff₀ hDenom).2 ?_).trans_lt hε₂
  calc
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hPow hε.le
    _ ≤ ε * (2 * C ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hε.le
      linarith

private theorem two_mul_bits_le_scaled_logCapacity (m : ℕ) :
    2 * (capacityBits (max 2 m) : ℝ) ≤ capacityLogFactor * logCapacity m := by
  let x := Real.log (max 2 m : ℕ)
  have hx : 0 ≤ x := Real.log_nonneg (by exact_mod_cast (show 1 ≤ max 2 m by omega))
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hBits := params_capacityBits_le_real_log m
  change 2 * (capacityBits (max 2 m) : ℝ) ≤ capacityLogFactor * (1 + x)
  apply (mul_le_mul_of_nonneg_left hBits (by norm_num : (0 : ℝ) ≤ 2)).trans
  change 2 * (1 + x / Real.log 2) ≤ (2 + 2 / Real.log 2) * (1 + x)
  have h₁ : 0 ≤ 2 / Real.log (2 : ℝ) := by positivity
  have h₂ : 0 ≤ 2 * x := by positivity
  calc
    _ ≤ 2 * (1 + x / Real.log 2) + (2 / Real.log 2 + 2 * x) :=
      le_add_of_nonneg_right (add_nonneg h₁ h₂)
    _ = _ := by ring

private theorem logCapacity_mono {n m : ℕ} (hn : n ≤ m) : logCapacity n ≤ logCapacity m := by
  unfold logCapacity
  have hN : 0 < ((max 2 n : ℕ) : ℝ) := by exact_mod_cast (show 0 < max 2 n by omega)
  have hM : ((max 2 n : ℕ) : ℝ) ≤ ((max 2 m : ℕ) : ℝ) := by
    exact_mod_cast max_le_max_left 2 hn
  exact add_le_add_right (Real.log_le_log hN hM) 1

/-- In the dense branch the inverse-conductance and log-capacity factors
in Theorem 5.8 are bounded by fixed powers of the global log capacity. -/
theorem schedulerDecomposition_factors {K : ℝ} (hK : 0 < K) {n m : ℕ} (hn : n ≤ m) :
    let L := logCapacity m
    let A := K * capacityLogFactor ^ 4
    let φ := schedulerConductance K m
    φ⁻¹ * logCapacity n ^ 5 ≤ A * L ^ 9 ∧
      φ⁻¹ ^ 3 * logCapacity n ^ 7 ≤ A ^ 3 * L ^ 19 := by
  let L := logCapacity m
  let A := K * capacityLogFactor ^ 4
  let φ := schedulerConductance K m
  have hLog (j : ℕ) : 0 ≤ logCapacity j := by
    unfold logCapacity
    have hBase : (1 : ℝ) ≤ ((max 2 j : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ max 2 j by omega)
    have h := Real.log_nonneg hBase
    linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hInv : 0 ≤ φ⁻¹ := (inv_pos.mpr (schedulerConductance_spec hK m).1).le
  have hInvBound : φ⁻¹ ≤ A * L ^ 4 := by
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (two_mul_bits_le_scaled_logCapacity m) 4) hK.le
    simpa [φ, A, L, schedulerConductance, mul_pow, mul_assoc] using h
  have hMon : logCapacity n ≤ L := logCapacity_mono hn
  constructor
  · calc
      _ ≤ (A * L ^ 4) * L ^ 5 := mul_le_mul hInvBound
        (pow_le_pow_left₀ (hLog n) hMon _) (pow_nonneg (hLog n) _) (mul_nonneg hA (pow_nonneg (hLog m) _))
      _ = _ := by ring
  · calc
      _ ≤ (A * L ^ 4) ^ 3 * L ^ 7 := mul_le_mul
        (pow_le_pow_left₀ hInv hInvBound _) (pow_le_pow_left₀ (hLog n) hMon _)
        (pow_nonneg (hLog n) _) (pow_nonneg (mul_nonneg hA (pow_nonneg (hLog m) _)) _)
      _ = _ := by ring

/-- Apply the executable conductance choice to the four work and edit
bounds supplied by a successful decomposition run. -/
theorem scheduler_decomposition_work {P : OnlineProgram} {C K : ℝ}
    {n m T : ℕ} {G : Graph} {S : Strategy} {ω : ℕ → ℝ}
    (hC : 0 ≤ C) (hK : 0 < K) (hn : n ≤ m)
    (h : SuccessfulDecomposition P C (schedulerConductance K m) n m T G S ω) :
    ∃ k : ℕ,
      let φ := schedulerConductance K m
      let state := interaction P n m 0 T φ G false S ω k
      let A := K * capacityLogFactor ^ 4
      let L := logCapacity m
      (state.done = true ∨ ¬ UnweightedInput state.G) ∧
      ∃ first rest, state.outputs = first :: rest ∧
        ValidDecompositionTrace C φ n m [] state.outputs ∧
        (first.work : ℝ) ≤ C * (n + m + 1) * A * L ^ 9 ∧
        (first.H.length : ℝ) ≤ C * (n + m + 1) * A * L ^ 9 ∧
        ∀ (j : ℕ) (o : Snapshot), state.outputs[j]? = some o →
          (o.work : ℝ) - first.work ≤ C * (j + 1) * A ^ 3 * L ^ 19 ∧
          (((rest.take j).map fun frame => frame.H.length).sum : ℝ) ≤
            C * (j + 1) * A ^ 3 * L ^ 19 := by
  let φ := schedulerConductance K m
  let A := K * capacityLogFactor ^ 4
  let L := logCapacity m
  obtain ⟨hInit, hUpdates⟩ := schedulerDecomposition_factors hK hn
  have hi : C * φ⁻¹ * (n + m + 1) * logCapacity n ^ 5 ≤ C * (n + m + 1) * A * L ^ 9 := by
    calc
      _ = (C * (n + m + 1)) * (φ⁻¹ * logCapacity n ^ 5) := by ring
      _ ≤ (C * (n + m + 1)) * (A * L ^ 9) :=
        mul_le_mul_of_nonneg_left hInit (by positivity)
      _ = _ := by ring
  have hu (j : ℕ) : C * φ⁻¹ ^ 3 * (j + 1) * logCapacity n ^ 7 ≤ C * (j + 1) * A ^ 3 * L ^ 19 := by
    calc
      _ = (C * (j + 1)) * (φ⁻¹ ^ 3 * logCapacity n ^ 7) := by ring
      _ ≤ (C * (j + 1)) * (A ^ 3 * L ^ 19) :=
        mul_le_mul_of_nonneg_left hUpdates (by positivity)
      _ = _ := by ring
  obtain ⟨k, hd, first, rest, hOut, hDecomp, hWork, hRows, hEach⟩ := h
  refine ⟨k, hd, first, rest, hOut, hDecomp, hWork.trans hi, hRows.trans hi, ?_⟩
  intro j o ho
  obtain ⟨hA, hB⟩ := hEach j o ho
  exact ⟨hA.trans (hu j), hB.trans (hu j)⟩

/-- A fixed polynomial capacity for child generations suffices throughout
the dense run. The power depends on the horizon exponent and the fixed
constant in the decomposition's record budget. -/
theorem exists_scheduler_context_exponent (Q : ℝ) (h : ℕ) :
    ∃ d : ℕ, ∀ {n m T k : ℕ}, 2 ≤ m → n ≤ m → T ≤ (n + m + 2) ^ h →
      (k : ℝ) ≤ Q * (n + m + T + 1) * logCapacity m ^ 19 →
      k + 1 ≤ m ^ d := by
  let q := ⌈max 1 Q⌉₊
  refine ⟨q + (3 * h + 4) + 19 + 1, ?_⟩
  intro n m T k hm hn hT hRecords
  have hq : Q ≤ (q : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
  have hm' : 1 ≤ m := by omega
  have hDimension : n + m + 2 ≤ m ^ 3 := by
    have hSq : 3 ≤ m * m := (by decide : 3 ≤ 2 * 2).trans (Nat.mul_le_mul hm hm)
    calc
      _ ≤ 3 * m := by omega
      _ ≤ (m * m) * m := Nat.mul_le_mul_right _ hSq
      _ = _ := by ring
  have hHorizon : T ≤ m ^ (3 * h) := by
    exact hT.trans (by simpa only [pow_mul] using Nat.pow_le_pow_left hDimension h)
  have hCombined : n + m + T + 1 ≤ m ^ (3 * h + 4) := by
    have h3 : 1 ≤ m ^ 3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hH : 1 ≤ m ^ (3 * h) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hStart : n + m + 1 ≤ m ^ 3 := by omega
    have hd₁ := Nat.mul_le_mul_left (m ^ 3) hH
    have hd₂ := Nat.mul_le_mul_right (m ^ (3 * h)) h3
    calc
      _ ≤ m ^ 3 + m ^ (3 * h) := by omega
      _ ≤ 2 * (m ^ 3 * m ^ (3 * h)) := by omega
      _ ≤ m * (m ^ 3 * m ^ (3 * h)) := Nat.mul_le_mul_right _ hm
      _ = _ := by rw [← pow_add]; rw [← pow_succ']; congr 1; omega
  have hLog : logCapacity m ≤ m := by
    unfold logCapacity
    rw [max_eq_right hm]
    have h := Real.log_le_sub_one_of_pos (show 0 < (m : ℝ) by positivity)
    linarith
  have hLog0 : 0 ≤ logCapacity m := by
    unfold logCapacity
    rw [max_eq_right hm]
    have h := Real.log_nonneg (show 1 ≤ (m : ℝ) by exact_mod_cast hm')
    linarith
  have hCoeff : q ≤ m ^ q := (Nat.lt_two_pow_self (n := q)).le.trans (Nat.pow_le_pow_left hm q)
  have hReal : (k : ℝ) ≤ (q : ℝ) * ((n : ℝ) + m + T + 1) * (m : ℝ) ^ 19 := by
    calc
      _ ≤ Q * ((n : ℝ) + m + T + 1) * logCapacity m ^ 19 := hRecords
      _ ≤ (q : ℝ) * ((n : ℝ) + m + T + 1) * logCapacity m ^ 19 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq (by positivity))
          (pow_nonneg hLog0 _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLog0 hLog _)
        (by positivity)
  have hNat : k ≤ q * (n + m + T + 1) * m ^ 19 := by exact_mod_cast hReal
  let e := q + (3 * h + 4) + 19
  have hFinal : k ≤ m ^ e := by
    apply hNat.trans
    dsimp [e]
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hCoeff hCombined)
  have hOne : 1 ≤ m ^ e := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc
    _ ≤ m ^ e + m ^ e := Nat.add_le_add hFinal hOne
    _ = 2 * m ^ e := by ring
    _ ≤ m * m ^ e := Nat.mul_le_mul_right _ hm
    _ = _ := by rw [← pow_succ']

private theorem PieceDegrees_mono_constant {C C' φ : ℝ} {p : ExpanderPiece}
    (hC : 0 < C) (hCC : C ≤ C') (hφ : 0 ≤ φ) (h : PieceDegrees C φ p) :
    PieceDegrees C' φ p := by
  obtain ⟨δ, hδ, hMin, hBirth, hLive, hRatio⟩ := h
  have hScale := mul_le_mul_of_nonneg_right hCC (sq_nonneg φ⁻¹)
  refine ⟨δ, hδ, hMin, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨hl, hu⟩ := hBirth v hv
    exact ⟨hl, hu.trans (mul_le_mul_of_nonneg_right hScale hδ.le)⟩
  · intro v hv
    exact (div_le_div_of_nonneg_left (mul_nonneg hφ hδ.le) hC hCC).trans (hLive v hv)
  · intro u v hv
    exact (hRatio u v hv).trans (mul_le_mul_of_nonneg_right hScale hv.le)

private theorem scheduler_logCapacity_nonneg (m : ℕ) : 0 ≤ logCapacity m := by
  have hBase : 1 ≤ ((max 2 m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ max 2 m by omega)
  exact add_nonneg (by norm_num) (Real.log_nonneg hBase)

theorem ValidDecomposition_mono_constant {C C' φ : ℝ} {n m : ℕ}
    {G : Graph} {pieces : List ExpanderPiece} (hC : 0 < C) (hCC : C ≤ C') (hφ : 0 ≤ φ)
    (h : ValidDecomposition C φ n m G pieces) : ValidDecomposition C' φ n m G pieces := by
  obtain ⟨hPart, hKeys, hParent, hEdges, hEach⟩ := h
  have hN : 0 ≤ (n : ℝ) := by positivity
  have hM : 0 ≤ (m : ℝ) := by positivity
  refine ⟨hPart, hKeys, hParent.trans ?_, hEdges.trans (mul_le_mul_of_nonneg_right hCC hM), ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hN)
      (pow_nonneg (scheduler_logCapacity_nonneg m) _)
  · intro p hp
    obtain ⟨hPL, hP, hBirth, hLive, hBU, hLU, hSub, hDegree, hExp, hContract⟩ := hEach p hp
    exact ⟨hPL.trans (mul_le_mul_of_nonneg_right hCC hN), hP, hBirth, hLive, hBU, hLU, hSub,
      PieceDegrees_mono_constant hC hCC hφ hDegree, hExp, hContract⟩

theorem ValidDecompositionTrace_mono_constant {C C' φ : ℝ} {n m : ℕ}
    {pieces : List ExpanderPiece} {frames : List Snapshot}
    (hC : 0 < C) (hCC : C ≤ C') (hφ : 0 ≤ φ)
    (h : ValidDecompositionTrace C φ n m pieces frames) :
    ValidDecompositionTrace C' φ n m pieces frames := by
  induction frames generalizing pieces with
  | nil => trivial
  | cons frame rest ih =>
    obtain ⟨edits, next, hDecode, hApply, hValid, hRest⟩ := h
    exact ⟨edits, next, hDecode, hApply, ValidDecomposition_mono_constant hC hCC hφ hValid, ih hRest⟩

/-- Real constants from the existence theorem can be rounded up to natural
constants before compiling the scheduler. All guarantees weaken monotonically. -/
theorem SuccessfulDecomposition_mono_constant {P : OnlineProgram} {C C' φ : ℝ}
    {n m T : ℕ} {G : Graph} {S : Strategy} {ω : ℕ → ℝ}
    (hC : 0 < C) (hCC : C ≤ C') (hφ : 0 ≤ φ)
    (h : SuccessfulDecomposition P C φ n m T G S ω) :
    SuccessfulDecomposition P C' φ n m T G S ω := by
  have hInit : C * φ⁻¹ * (n + m + 1) * logCapacity n ^ 5 ≤
      C' * φ⁻¹ * (n + m + 1) * logCapacity n ^ 5 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC (inv_nonneg.mpr hφ))
        (by positivity)) (pow_nonneg (scheduler_logCapacity_nonneg n) _)
  have hUpdate (j : ℕ) : C * φ⁻¹ ^ 3 * (j + 1) * logCapacity n ^ 7 ≤
      C' * φ⁻¹ ^ 3 * (j + 1) * logCapacity n ^ 7 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC (pow_nonneg (inv_nonneg.mpr hφ) _))
        (by positivity)) (pow_nonneg (scheduler_logCapacity_nonneg n) _)
  obtain ⟨k, hd, first, rest, hOut, hTrace, hWork, hLen, hEach⟩ := h
  refine ⟨k, hd, first, rest, hOut, ValidDecompositionTrace_mono_constant hC hCC hφ hTrace,
    hWork.trans hInit, hLen.trans hInit, ?_⟩
  intro j o ho
  obtain ⟨hW, hL⟩ := hEach j o ho
  exact ⟨hW.trans (hUpdate j), hL.trans (hUpdate j)⟩

/-- Choose one decomposer and integer constants that the physical
program can store as literals. -/
theorem scheduler_choose_decomposer (h58 : bernsteinTheorem58) (h : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ (decomposer : OnlineProgram) (C K : ℕ), 1 ≤ C ∧ 1 ≤ K ∧
      ∀ (n m T : ℕ) (G : Graph) (S : Strategy),
        ValidGraph n G → G.length ≤ m → UnweightedInput G →
        T ≤ (n+m+2)^h → Measurable S →
        successLowerBound m c ≤ continuousTapeLaw
          {ω | SuccessfulDecomposition decomposer C (schedulerConductance K m) n m T G S ω} := by
  obtain ⟨P,C₀,K₀,hC,hK,good⟩ := h58 h c hc
  let C := ⌈C₀⌉₊
  let K := ⌈K₀⌉₊
  have coverC : C₀ ≤ (C : ℝ) := Nat.le_ceil _
  have coverK : K₀ ≤ (K : ℝ) := Nat.le_ceil _
  have oneC : 1 ≤ C := by exact_mod_cast hC.trans coverC
  have oneK : 1 ≤ K := by exact_mod_cast hK.trans coverK
  refine ⟨P,C,K,oneC,oneK,?_⟩
  intro n m T G S valid cap unit horizon measurable
  have logPos : 0 < logCapacity m := by
    unfold logCapacity
    have h : 0 ≤ Real.log (max 2 m : ℕ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ max 2 m by omega))
    linarith
  have kpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  obtain ⟨pos,bound⟩ := schedulerConductance_spec kpos m
  have larger : (K * logCapacity m^4)⁻¹ ≤ (K₀ * logCapacity m^4)⁻¹ := by
    have k₀pos : 0 < K₀ := by linarith
    apply (inv_le_inv₀ (mul_pos kpos (pow_pos logPos _)) (mul_pos k₀pos (pow_pos logPos _))).mpr
    exact mul_le_mul_of_nonneg_right coverK (pow_nonneg logPos.le _)
  exact (good n m T G S _ valid cap unit horizon measurable pos (bound.trans larger)).trans
    (MeasureTheory.measure_mono fun _ hOK =>
      SuccessfulDecomposition_mono_constant (by linarith) coverC pos.le hOK)

/-- The additive tolerance used by the child costs a fixed twentieth
power of the global logarithmic scale per inverse-accuracy factor. -/
theorem scheduler_accuracy_inv_bound {C K ε : ℝ}
    (hC : 0 < C) (hK : 0 < K) (hε : 0 < ε) (m : ℕ) :
    (schedulerAccuracy C (schedulerConductance K m) ε)⁻¹ ≤
      additiveScaleConstant C K * logCapacity m ^ 20 * ε⁻¹ := by
  let L := logCapacity m
  let A := K * capacityLogFactor ^ 4
  let φ := schedulerConductance K m
  have hp : 0 < φ := (schedulerConductance_spec hK m).1
  have hInverse : φ⁻¹ ≤ A * L ^ 4 := by
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (two_mul_bits_le_scaled_logCapacity m) 4) hK.le
    simpa [φ, A, L, schedulerConductance, mul_pow, mul_assoc] using h
  have hPower := pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hInverse 5
  calc
    _ = 2 * C ^ 2 * φ⁻¹ ^ 5 * ε⁻¹ := by
      change (ε * φ ^ 5 / (2 * C ^ 2))⁻¹ = _
      field_simp [ne_of_gt hε, ne_of_gt hp, ne_of_gt hC]
    _ ≤ 2 * C ^ 2 * (A * L ^ 4) ^ 5 * ε⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPower (by positivity))
        (inv_nonneg.mpr hε.le)
    _ = _ := by simp only [additiveScaleConstant, A, L, mul_pow]; ring

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (C K m : ℕ) (ε : ℝ)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false)
    (hBits : s.rr 2 = capacityBits (max 2 m)) (hε : s.rr 0 = ε),
    let t := (arithmeticStep (schedulerParametersCode C K))^[13] s
    t.pc = 13 ∧ t.halted = false ∧
      t.rr 6 = schedulerConductance K m ∧
      t.rr 7 = schedulerAccuracy C (schedulerConductance K m) ε ∧
      t.nm = s.nm ∧ t.rm = s.rm) ∧
  (∀ {K : ℝ} (hK : 0 < K) (m : ℕ),
    0 < schedulerConductance K m ∧ schedulerConductance K m ≤ (K * logCapacity m ^ 4)⁻¹) ∧
  (∀ {C φ ε : ℝ} (hC : 1 ≤ C) (hφ : 0 < φ) (hφ₁ : φ ≤ 1)
    (hε : 0 < ε) (hε₂ : ε < 1 / 2),
    0 < schedulerAccuracy C φ ε ∧ schedulerAccuracy C φ ε < 1 / 2) ∧
  (∀ {K : ℝ} (hK : 0 < K) {n m : ℕ} (hn : n ≤ m),
    let L := logCapacity m
    let A := K * capacityLogFactor ^ 4
    let φ := schedulerConductance K m
    φ⁻¹ * logCapacity n ^ 5 ≤ A * L ^ 9 ∧
      φ⁻¹ ^ 3 * logCapacity n ^ 7 ≤ A ^ 3 * L ^ 19) ∧
  (∀ {P : OnlineProgram} {C K : ℝ}
    {n m T : ℕ} {G : Graph} {S : Strategy} {ω : ℕ → ℝ}
    (hC : 0 ≤ C) (hK : 0 < K) (hn : n ≤ m)
    (h : SuccessfulDecomposition P C (schedulerConductance K m) n m T G S ω),
    ∃ k : ℕ,
      let φ := schedulerConductance K m
      let state := interaction P n m 0 T φ G false S ω k
      let A := K * capacityLogFactor ^ 4
      let L := logCapacity m
      (state.done = true ∨ ¬ UnweightedInput state.G) ∧
      ∃ first rest, state.outputs = first :: rest ∧
        ValidDecompositionTrace C φ n m [] state.outputs ∧
        (first.work : ℝ) ≤ C * (n + m + 1) * A * L ^ 9 ∧
        (first.H.length : ℝ) ≤ C * (n + m + 1) * A * L ^ 9 ∧
        ∀ (j : ℕ) (o : Snapshot), state.outputs[j]? = some o →
          (o.work : ℝ) - first.work ≤ C * (j + 1) * A ^ 3 * L ^ 19 ∧
          (((rest.take j).map fun frame => frame.H.length).sum : ℝ) ≤
            C * (j + 1) * A ^ 3 * L ^ 19) ∧
  (∀ (Q : ℝ) (h : ℕ),
    ∃ d : ℕ, ∀ {n m T k : ℕ}, 2 ≤ m → n ≤ m → T ≤ (n + m + 2) ^ h →
      (k : ℝ) ≤ Q * (n + m + T + 1) * logCapacity m ^ 19 →
      k + 1 ≤ m ^ d) ∧
  (∀ {C C' φ : ℝ} {n m : ℕ}
    {G : Graph} {pieces : List ExpanderPiece} (hC : 0 < C) (hCC : C ≤ C') (hφ : 0 ≤ φ)
    (h : ValidDecomposition C φ n m G pieces),
    ValidDecomposition C' φ n m G pieces) ∧
  (∀ {C C' φ : ℝ} {n m : ℕ}
    {pieces : List ExpanderPiece} {frames : List Snapshot}
    (hC : 0 < C) (hCC : C ≤ C') (hφ : 0 ≤ φ)
    (h : ValidDecompositionTrace C φ n m pieces frames),
    ValidDecompositionTrace C' φ n m pieces frames) ∧
  (∀ {P : OnlineProgram} {C C' φ : ℝ}
    {n m T : ℕ} {G : Graph} {S : Strategy} {ω : ℕ → ℝ}
    (hC : 0 < C) (hCC : C ≤ C') (hφ : 0 ≤ φ)
    (h : SuccessfulDecomposition P C φ n m T G S ω),
    SuccessfulDecomposition P C' φ n m T G S ω) ∧
  (∀ (h58 : bernsteinTheorem58) (h : ℕ) (c : ℝ) (hc : 0 < c),
    ∃ (decomposer : OnlineProgram) (C K : ℕ), 1 ≤ C ∧ 1 ≤ K ∧
      ∀ (n m T : ℕ) (G : Graph) (S : Strategy),
        ValidGraph n G → G.length ≤ m → UnweightedInput G →
        T ≤ (n+m+2)^h → Measurable S →
        successLowerBound m c ≤ continuousTapeLaw
          {ω | SuccessfulDecomposition decomposer C (schedulerConductance K m) n m T G S ω}) ∧
  (∀ {C K ε : ℝ}
    (hC : 0 < C) (hK : 0 < K) (hε : 0 < ε) (m : ℕ),
    (schedulerAccuracy C (schedulerConductance K m) ε)⁻¹ ≤
      additiveScaleConstant C K * logCapacity m ^ 20 * ε⁻¹) :=
  ⟨@schedulerParametersCode_correct,
    @schedulerConductance_spec,
    @schedulerAccuracy_spec,
    @schedulerDecomposition_factors,
    @scheduler_decomposition_work,
    @exists_scheduler_context_exponent,
    @ValidDecomposition_mono_constant,
    @ValidDecompositionTrace_mono_constant,
    @SuccessfulDecomposition_mono_constant,
    @scheduler_choose_decomposer,
    @scheduler_accuracy_inv_bound⟩

#print axioms solution
