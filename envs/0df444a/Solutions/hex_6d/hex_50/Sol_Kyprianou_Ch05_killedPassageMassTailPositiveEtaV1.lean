-- Prove2me | solution 1 for Kyprianou.Ch05.killedPassageMassTailPositiveEtaV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:51:00.565082+00:00
-- url     : https://prove2.me/submissions/a7f4b77c-6ac7-4645-810a-ad59f2be6224

import Theorems.hex_ea.hex_38.Thm_Kyprianou_Ch05_monotonePassageClockNonnegativeV1
import Theorems.hex_fa.hex_07.Thm_Kyprianou_Ch05_killedPassageProbabilityClockV1
import Theorems.hex_04.hex_33.Thm_Kyprianou_Ch05_killedPotentialTailClockV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- The existing path-clock formulas identify finite-passage mass with the positive killing rate times the potential tail. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (hInfinite : Pi (Ioi (0 : ℝ)) = ⊤)
    (U : ℝ → Measure ℝ) (hPotential : IsKilledPotentialFamily P Y death U)
    (heta : 0 < eta) (x : ℝ) (hx : 0 ≤ x) :
    P {w | PassageFinite Y death x w} = ENNReal.ofReal eta * U 0 (Ioi x) := by
  obtain ⟨T,hTm,hT⟩ := monotonePassageClockNonnegativeV1 x hx
  rw [killedPassageProbabilityClockV1 P Y death eta hKilled x T hTm hT,
    killedPotentialTailClockV1 P Y death eta hKilled d Pi Phi hTriplet
      hLaplaceLaw U hPotential heta x T hTm hT hx]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro w
  by_cases ht : T (fun t => Y t w) = ⊤
  · simp [ht]
  · simp only [ht,ne_eq,not_false_eq_true,if_true]
    rw [← ENNReal.ofReal_mul heta.le]
    congr 1
    field_simp
