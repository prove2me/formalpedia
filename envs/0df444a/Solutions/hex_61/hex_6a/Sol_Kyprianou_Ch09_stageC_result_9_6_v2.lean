-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_6_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T05:51:37.465693+00:00
-- url     : https://prove2.me/submissions/d8e71ccd-7f86-44f8-9d64-93bbda32343a

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Theorems.hex_13.hex_aa.Thm_Kyprianou_Ch09_AppellLane_sourceExpSupMoment
import Theorems.hex_01.hex_c1.Thm_Kyprianou_Ch09_AppellLane_constructAppellFromMoment
import Theorems.hex_b5.hex_b3.Thm_Kyprianou_Ch09_stageC_result_9_10
import Theorems.hex_37.hex_ad.Thm_Kyprianou_Ch09_AppellLane_appellOptimalFromSigns

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch09
open scoped NNReal

/-- Exact corrected Theorem 9.6, validating a genuinely a.e.-measurable
independent exponential clock. It includes the degenerate root at zero. -/
theorem solution :
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
    (hX : B1.SourceModel P X F)
    (hClock : AEMeasurable e ν)
    (hJump : B1.IsJumpMeasureFor P X jumpMeasure)
    (hn : 1 ≤ n) (hq : 0 < q)
    (hmoment : B1.PositiveJumpMoment jumpMeasure n)
    (hExp : B1.ExponentialHorizon ν q e),
    ∃ Q : ℕ → Polynomial ℝ,
      B1.AppellPolynomialFamily (P.prod ν)
        (B1.expMaximum X e) n Q ∧
      ∃ z : ℝ, 0 ≤ z ∧ (Q n).eval z = 0 ∧
        (∀ y : ℝ, 0 ≤ y → (Q n).eval y = 0 → y ≤ z) ∧
        ∀ x : ℝ,
          let τ := fun ω => B1.firstWeakAbove
            (fun t ξ => x + X t ξ) z ω
          B1.AdmissibleStop F τ ∧
          B1.optionValue P F X (B1.powerGain n) q x (fun _ => 0) =
            B1.appellCandidateValue P ν X e (Q n) z x ∧
          B1.optionValue P F X (B1.powerGain n) q x (fun _ => 0) =
            (∫ ω, B1.stoppedGain X (B1.powerGain n) q x
              (fun _ => 0) τ ω ∂P) := by
  intro Ω E _ _ P _ ν _ F X e piJump q n hX hClock hJump hn hq hmoment hExp
  obtain ⟨hY,hY0,hYn⟩ := AppellLane.sourceExpSupMoment P ν F X e piJump q n
    hX hClock hJump hn hq hmoment hExp
  obtain ⟨Q,hQ⟩ := AppellLane.constructAppellFromMoment
    (P.prod ν) (B1.expMaximum X e) n hn hY hY0 hYn
  obtain ⟨z,hz,hroot,hlargest,hbelow,habove,hinc⟩ :=
    stageC_result_9_10 P ν F X e piJump q n Q hX hJump hn hq hmoment hExp hQ
  have hG0 (u : ℝ) (hu : z ≤ u) : 0 ≤ (Q n).eval u :=
    hu.eq_or_lt.elim (fun h => by rw [← h, hroot])
      (fun h => (habove u h).le)
  refine ⟨Q,hQ,z,hz,hroot,hlargest,?_⟩
  intro x
  exact (AppellLane.appellOptimalFromSigns P ν F X e q hX hq hExp hY hY0 Q n hn hQ z hz
    (fun u hu h => hbelow u hu h.le) hG0 hinc x).2
