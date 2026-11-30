-- Prove2me | solution 1 for Kyprianou.Ch06.shiftedClockRationalPathFunctional
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:28:29.500079+00:00
-- url     : https://prove2.me/submissions/c177a3d5-9465-45f7-9e3b-ce3542a810a6

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The original regeneration law transfers the raw clock functionals to
the future path at a finite contact stopping time. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hReg : LocalTimeRegeneration P F X L)
    (hzero : ∀ᵐ w ∂P, L 0 w = 0)
    (U : Omega → WithTop NNReal) (hU : IsStopTime F U)
    (hContact : P {w | U w ≠ ⊤ ∧ X ((U w).untopD 0) w ≠
      runningMaximum X ((U w).untopD 0) w} = 0)
    (f : ℚ≥0 → (NNReal → ℝ) → NNReal)
    (hf : ∀ q, Measurable (f q))
    (hEq : ∀ q : ℚ≥0, ∀ᵐ w ∂P, L (q:NNReal) w = f q (fun u => X u w)) :
    ∀ᵐ w ∂P, U w ≠ ⊤ → ∀ q : ℚ≥0,
      L ((U w).untopD 0+(q:NNReal)) w - L ((U w).untopD 0) w =
      f q (fun u => X ((U w).untopD 0+u) w-X ((U w).untopD 0) w) := by
  let path := NNReal → ℝ × ℝ × NNReal
  let p (z : path) : NNReal → ℝ := fun u => (z u).1
  have hp : Measurable p := measurable_pi_lambda _ (fun u => (measurable_pi_apply u).fst)
  let B : Set path := {z | ¬ ∀ q : ℚ≥0, (z (q:NNReal)).2.2 = f q (p z)}
  have hB : MeasurableSet B := by
    apply MeasurableSet.compl
    change MeasurableSet {z : path | ∀ q : ℚ≥0, (z (q:NNReal)).2.2 = f q (p z)}
    have he : {z : path | ∀ q : ℚ≥0, (z (q:NNReal)).2.2 = f q (p z)} =
        ⋂ q : ℚ≥0, {z | (z (q:NNReal)).2.2 = f q (p z)} := by ext z; simp
    rw [he]
    exact MeasurableSet.iInter fun q =>
      measurableSet_eq_fun ((measurable_pi_apply (q:NNReal)).snd.snd) ((hf q).comp hp)
  have hB0 : P {w | OriginalLocalTimeTriple X L w ∈ B} = 0 := by
    apply ae_iff.mp
    filter_upwards [hzero,ae_all_iff.mpr hEq] with w hz hw
    intro q
    simpa [OriginalLocalTimeTriple,p,hz] using hw q
  have h := hReg U hU hContact univ MeasurableSet.univ B hB
  rw [hB0,mul_zero] at h
  apply ae_iff.mpr
  have he : {w | ¬ (U w ≠ ⊤ → ∀ q : ℚ≥0,
      L ((U w).untopD 0+(q:NNReal)) w-L ((U w).untopD 0) w =
      f q (fun u => X ((U w).untopD 0+u) w-X ((U w).untopD 0) w))} =
      {w | U w ≠ ⊤ ∧ w ∈ (univ : Set Omega) ∧ ShiftedLocalTimeTriple X L U w ∈ B} := by
    ext w
    by_cases ht : U w = ⊤
    · simp [ht]
    · change (¬ (U w ≠ ⊤ → ∀ q : ℚ≥0, L ((U w).untopD 0+(q:NNReal)) w-L ((U w).untopD 0) w = f q (fun u => X ((U w).untopD 0+u) w-X ((U w).untopD 0) w))) ↔ (U w ≠ ⊤ ∧ w ∈ (univ : Set Omega) ∧ ShiftedLocalTimeTriple X L U w ∈ B)
      simp only [mem_univ,true_and]
      rw [and_iff_right ht]
      change _ ↔ ¬ ∀ q : ℚ≥0, (ShiftedLocalTimeTriple X L U w (q:NNReal)).2.2 = f q (p (ShiftedLocalTimeTriple X L U w))
      rw [ShiftedLocalTimeTriple,if_neg ht]
      exact not_congr ⟨fun h => h ht,fun h _ => h⟩
  rw [he]
  exact h
