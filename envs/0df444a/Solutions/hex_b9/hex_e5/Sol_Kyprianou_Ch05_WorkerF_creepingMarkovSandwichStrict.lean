-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.creepingMarkovSandwichStrict
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:29:19.262837+00:00
-- url     : https://prove2.me/submissions/6e637164-295d-440c-a152-a7dddb0f50a8

import Theorems.hex_a2.hex_c0.Thm_Kyprianou_Ch05_WorkerF_killedCreepingMarkedRegenerationStrict
import Theorems.hex_e8.hex_e0.Thm_Kyprianou_Ch05_creepingProbabilitySandwichOfIntersectionV1
import Theorems.hex_69.hex_09.Thm_Kyprianou_Ch05_jointMonotonePassageClockBorelV1
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_a0.hex_0a.Thm_Kyprianou_Ch05_killedMarkedEventNullMeasurableV1
import Theorems.hex_88.hex_4a.Thm_Kyprianou_Ch05_creepingProbabilityRangeV1
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- Regeneration on the singleton lower mark b gives the exact intersection mass p(a)p(b). The elementary probability sandwich then gives both requested inequalities. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hStrict : ∀ᵐ w ∂P, StrictMono (fun t : NNReal => Y t w))
    (hPos : eta < Phi 1) :
    let p := creepingProbability P Y death
    ∀ a b : ℝ, 0 < a → 0 < b →
      p a * p b ≤ p (a+b) ∧ p (a+b) ≤ p a * p b + 1-p b := by
  dsimp only
  intro a b ha hb
  let p := creepingProbability P Y death
  let x := a+b
  let A : Set Omega := {w | PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0}
  let B : Set Omega := {w | PassageFinite Y death b w ∧ passageOvershoot Y death b w = 0}
  have hx : 0 < x := add_pos ha hb
  have hbx : b < x := by dsimp [x]; linarith
  have hsub : ({b} : Set ℝ) ⊆ Iio x := by
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact hbx
  obtain ⟨s,hlo,hup⟩ := WorkerF.killedCreepingMarkedRegenerationStrict P Y Yleft death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hLeft hStrict hPos b hb
  let D : Omega → ENNReal := fun w =>
    if Y (s w) w ∈ ({b} : Set ℝ) then ENNReal.ofReal (Real.exp (-eta*(s w : ℝ))) else 0
  have hBmass : P B = ENNReal.ofReal (p b) := by
    change P B = ENNReal.ofReal (P B).toReal
    exact (ENNReal.ofReal_toReal (measure_ne_top P B)).symm
  have hL : P B = ∫⁻ w, D w ∂P := by
    simpa [B,D,passageOvershoot,sub_eq_zero] using hlo {b} (measurableSet_singleton b)
  have hU := hup x hbx.le {b} (measurableSet_singleton b) hsub
  have hAB : P (A ∩ B) = (P B)*ENNReal.ofReal (p a) := by
    rw [hL,← lintegral_mul_const' (ENNReal.ofReal (p a)) D ENNReal.ofReal_ne_top]
    have he : A ∩ B = {w | PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0 ∧
        PassageFinite Y death b w ∧ Y (passageFiniteTime Y death b w) w ∈ ({b} : Set ℝ)} := by
      ext w
      simp [A,B,passageOvershoot,sub_eq_zero,and_assoc]
    rw [he,hU]
    apply lintegral_congr
    intro w
    by_cases hw : Y (s w) w ∈ ({b} : Set ℝ)
    · have hy := Set.mem_singleton_iff.mp hw
      have hg : x-Y (s w) w = a := by dsimp [x]; linarith
      change (if Y (s w) w ∈ ({b} : Set ℝ) then _ else 0) = D w * _
      rw [if_pos hw,hg]
      simp only [D,if_pos hw]
      rfl
    · change (if Y (s w) w ∈ ({b} : Set ℝ) then _ else 0) = D w * _
      simp only [D,if_neg hw,zero_mul]
  obtain ⟨T,hTm,hT⟩ := jointMonotonePassageClockBorelV1
  obtain ⟨E,hEm,hE⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  have hBn : NullMeasurableSet B P := by
    simpa [B,passageOvershoot,sub_eq_zero] using
      killedMarkedEventNullMeasurableV1 P Y death eta hKilled T hTm hT E hEm hE b hb {b} (measurableSet_singleton b)
  have hpa := (creepingProbabilityRangeV1 P Y death a).1
  have hpb := (creepingProbabilityRangeV1 P Y death b).1
  have hAB' : P (A ∩ B) = ENNReal.ofReal (p a*p b) := by
    rw [hAB,hBmass,ENNReal.ofReal_mul hpa,mul_comm]
  exact creepingProbabilitySandwichOfIntersectionV1 P A B hBn (p a) (p b) hBmass hpa hpb hAB'
