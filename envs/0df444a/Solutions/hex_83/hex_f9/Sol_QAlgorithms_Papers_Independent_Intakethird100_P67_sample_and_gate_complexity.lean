-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P67.sample_and_gate_complexity
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:31:19.225166+00:00
-- url     : https://prove2.me/submissions/5bdd1c4e-1cbb-497e-bb39-a269c0a0ee6f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_15.hex_cf.Thm_QAlgorithms_Papers_Independent_Intakethird100_P67_finite_copy_emulator
import Theorems.hex_f1.hex_d4.Thm_QAlgorithms_Papers_Independent_Intakethird100_P67_ideal_spectral_error
open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P67
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000

private lemma dim_pos {n k : ℕ} (a : Fin k) (phi : Fin k → EuclideanSpace ℂ (Qubits n))
    (hp : ∀ j, IsState (phi j)) (hg : Generates (pureSamples phi)) :
    1 ≤ sampleDimension (pureSamples phi) := by
  have hs := (hg (pureSamples phi a)).mp (Submodule.subset_span
    (show pureSamples phi a ∈ {X | ∃ w : List (Fin k), w ≠ [] ∧ X = (w.map (pureSamples phi)).prod}
      from ⟨[a], by simp, by simp⟩))
  by_contra! h
  have hz : sampleDimension (pureSamples phi) = 0 := by omega
  unfold sampleDimension at hz
  have hpi : samplePi (pureSamples phi) = 0 :=
    Matrix.toEuclideanLin.injective (by
      rw [map_zero]
      exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz))
  rw [hpi, zero_mul, zero_mul] at hs
  have hv : phi a = 0 := by
    ext i
    have hi := congrArg (fun M => M i i) hs.symm
    simpa [pureSamples, pureDensity] using hi
  have := hp a
  simp [IsState, hv] at this

private lemma calls_bound (d : ℕ) (l e : ℝ) (hl : 0 ≤ l) (hlt : l < 1) (he : 0 < e) :
    4 * (precisionRounds d l e : ℝ) + 1 ≤
      37 * (1 + Real.log (d+1) + Real.log (1+e⁻¹)) / (1-l) := by
  have hd := Real.log_nonneg (show (1:ℝ) ≤ d+1 by simp)
  have hi := Real.log_nonneg (show (1:ℝ) ≤ 1+e⁻¹ by simp [he.le])
  have hg := sub_pos.mpr hlt
  apply (le_div_iff₀ hg).mpr
  unfold precisionRounds
  split
  · push_cast
    linarith
  next h =>
    have hd' : (1:ℝ) < d := by exact_mod_cast Nat.lt_of_not_ge h
    have hp := sub_pos.mpr hd'
    have hb : Real.log (8 * e⁻¹ ^ 2 * (d - 1 : ℝ)) ≤
        8 * (1 + Real.log (d+1) + Real.log (1+e⁻¹)) := by
      rw [Real.log_mul (by positivity) hp.ne', Real.log_mul (by norm_num) (by positivity),
        Real.log_pow]
      push_cast
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num),
        Real.log_le_log hp (show (d:ℝ)-1 ≤ d+1 by linarith),
        Real.log_le_log (inv_pos.mpr he) (show e⁻¹ ≤ 1+e⁻¹ by linarith)]
    generalize hx : Real.log (8 * e⁻¹ ^ 2 * (d - 1 : ℝ)) / (1-l) = x
    have hxb := (le_div_iff₀ hg).mp (show x ≤ 8 * (1 + Real.log (d+1) + Real.log (1+e⁻¹)) / (1-l)
      by rw [← hx]; exact div_le_div_of_nonneg_right hb hg.le)
    by_cases h0 : x ≤ 0
    · rw [Nat.ceil_eq_zero.mpr h0]
      norm_num
      linarith
    · have h1 : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.mpr (lt_of_not_ge h0)
      rw [max_eq_right h1]
      linarith [mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (le_of_not_ge h0)).le hg.le]

private lemma accounting (A R e L g D : ℝ) (m : ℕ)
    (ha : 0 < A) (hr : 1 ≤ R) (he : 0 < e) (he' : e < 1) (hg : 0 < g)
    (hd : 1 ≤ D) (hb : R ≤ 37 * L / g)
    (hm : m = max 1 ⌈2*A*R/e⌉₊) :
    A * R * m ≤ (A * (2*A+1) * 37^2) * D^2 * e⁻¹ / g^2 * L^2 ∧
    A * R / m ≤ e/2 := by
  have hrp : 0 < R := by linarith
  have hx : 0 < 2*A*R/e := by positivity
  have hc : 1 ≤ ⌈2*A*R/e⌉₊ := Nat.ceil_pos.mpr hx
  rw [max_eq_right hc] at hm
  subst m
  constructor
  · have hu : (⌈2*A*R/e⌉₊ : ℝ) ≤ (2*A+1)*R/e := by
      refine (Nat.ceil_lt_add_one hx.le).le.trans ?_
      rw [div_add_one he.ne']
      exact div_le_div_of_nonneg_right (by linarith) he.le
    calc
      _ ≤ A * R * ((2*A+1)*R/e) := by gcongr
      _ = A * (2*A+1) * R^2 / e := by ring
      _ ≤ A * (2*A+1) * (37*L/g)^2 / e := by gcongr
      _ = (A * (2*A+1) * 37^2) * 1^2 * e⁻¹ / g^2 * L^2 := by ring
      _ ≤ _ := by gcongr
  · have hm' := Nat.le_ceil (2*A*R/e)
    apply (div_le_iff₀ (hx.trans_le hm')).mpr
    linarith [(div_le_iff₀ he).mp hm']

theorem solution :
    ∃ (C c : ℝ) (power : ℕ) (F : EmulatorFamily), 0 < C ∧ 0 < c ∧
    ∀ (n k : ℕ), 2 ≤ k → ∀ (a : Fin k) (phi : Fin k → EuclideanSpace ℂ (Qubits n)),
      (∀ j, IsState (phi j)) → Generates (pureSamples phi) →
      ∀ eps : ℝ, 0 < eps → eps < 1 →
      let d := sampleDimension (pureSamples phi)
      let lam := lambdaPerp phi a
      let T := precisionRounds d lam eps
      let m := max 1 ⌈c * (4*T+1) / eps⌉₊
      let budget := C * (d : ℝ)^2 * eps⁻¹ / (1-lam)^2 * slowFactor d eps power
      (∀ h : Fin T → Fin k, ((F n k a T m h).copies : ℝ) ≤ budget ∧
        ((F n k a T m h).gates.length : ℝ) ≤ budget * n) ∧
      (∀ (U : Matrix.unitaryGroup (Qubits n) ℂ) (rho : Matrix (Qubits n) (Qubits n) ℂ),
        IsDensityMatrix rho → InSampleSupport (pureSamples phi) rho →
        traceDistance
          (∑ h : Fin T → Fin k, (historyWeight (nonanchorProbability a) h : ℂ) •
            (F n k a T m h).output (inputOutputRecords phi (U : Matrix (Qubits n) (Qubits n) ℂ)) rho)
          (densityConjugation (U : Matrix (Qubits n) (Qubits n) ℂ) rho) ≤ eps) := by
  obtain ⟨A, F, ha, hf⟩ := finite_copy_emulator
  refine ⟨A * (2*A+1) * 37^2, 2*A, 2, F, by positivity, by positivity, ?_⟩
  intro n k hk a phi hp hg eps he he' d lam T m budget
  have hd : 1 ≤ d := dim_pos a phi hp hg
  obtain ⟨hl, hlt, _, hs, hone⟩ :=
    ideal_spectral_error phi a (by simpa using hk) hp hg
  have hm : 1 ≤ m := le_max_left _ _
  obtain ⟨hcost, herr⟩ := hf n k hk a T m hm
  obtain ⟨hbudget, hsim⟩ := accounting A (4*T+1) eps
    (1 + Real.log (d+1) + Real.log (1+eps⁻¹)) (1-lam) d m ha
    (by simp) he he' (sub_pos.mpr hlt) (by exact_mod_cast hd)
    (calls_bound d lam eps hl hlt he) rfl
  constructor
  · intro h
    exact ⟨(hcost h).1.trans hbudget,
      (hcost h).2.trans (mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg n))⟩
  intro U rho hr hin
  refine (herr phi hp U rho hr hin).trans ?_
  have hi : traceDistance (emulate phi a (U : Matrix (Qubits n) (Qubits n) ℂ) T rho)
      (densityConjugation (U : Matrix (Qubits n) (Qubits n) ℂ) rho) ≤ eps/2 := by
    by_cases h : d ≤ 1
    · have ht : T = 0 := if_pos h
      rw [ht, hone (le_antisymm h hd) U rho hr hin]
      simpa [traceDistance, traceNorm] using (show (0:ℝ) ≤ eps/2 by positivity)
    have ht : T = max 1 ⌈Real.log (8 * eps⁻¹ ^ 2 * (d - 1 : ℝ)) / (1-lam)⌉₊ := if_neg h
    apply hs U rho hr hin (eps/2) (by positivity) (by linarith)
      (show 2 ≤ d by omega) T (by rw [ht]; exact le_max_left _ _)
    rw [show 2 * (eps/2)⁻¹ ^ 2 = 8 * eps⁻¹ ^ 2 by rw [inv_div]; ring, ht]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  exact (add_le_add hi hsim).trans (by linarith)
