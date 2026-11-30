-- Prove2me | solution 1 for Kyprianou.Ch05.unkilledPositiveJointTailLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:29:41.282068+00:00
-- url     : https://prove2.me/submissions/598681d1-68e5-4541-854e-660bd7dc4a1e

import Theorems.hex_0e.hex_f3.Thm_Kyprianou_Ch05_unkilledPotentialLocalFiniteV1
import Theorems.hex_fc.hex_b2.Thm_Kyprianou_Ch05_subordinatorPotentialRenewalLimits
import Theorems.hex_d3.hex_78.Thm_Kyprianou_Ch05_positiveTailFiniteFromLevyIntegrabilityV1
import Theorems.hex_7b.hex_ac.Thm_Kyprianou_Ch05_subordinatorTailIntegrabilityV1
import Theorems.hex_2b.hex_3f.Thm_Kyprianou_Ch05_positiveJointTailRenewalLimitV1
import Theorems.hex_f4.hex_9a.Thm_Kyprianou_Ch05_unkilledPositiveJointTailMapV1
import Theorems.hex_21.hex_a1.Thm_Kyprianou_Ch05_unkilledPassageAlmostSureV1
import Theorems.hex_53.hex_04.Thm_Kyprianou_Ch05_unkilledPassagePairAEMeasurablePositiveV1
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Specialise the Blackwell joint-tail limit to the passage pair. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (hFiniteMean : Integrable (Y (1 : NNReal)) P)
    (hPositiveMean : 0 < ∫ w, Y 1 w ∂P)
    (hNonLattice : NonLatticeMeasure (U 0))
    (a b : Real) (ha : 0 < a) (hb : 0 ≤ b) :
    Tendsto (fun x : Real =>
      ((Measure.map (fun w : Omega => (passageOvershoot Y death x w,
        passageUndershoot Y Yleft death x w)) P) (Ioi a ×ˢ Ioi b)).toReal) atTop
      (nhds ((∫ t in Ici 0, (if b < t then (Pi (Ioi (a+t))).toReal else 0) ∂volume) /
        (∫ w, Y 1 w ∂P))) := by
  have hfinite := unkilledPotentialLocalFiniteV1 P Y death hKilled U hPotential
    hFiniteMean hPositiveMean
  have hBlackwell := (subordinatorPotentialRenewalLimits P Y death hKilled U hPotential
    hFiniteMean hPositiveMean).1 hNonLattice
  have hfin (r : Real) (hr : 0 < r) : Pi (Ioi r) ≠ ⊤ :=
    (positiveTailFiniteFromLevyIntegrabilityV1 Pi hTriplet.2.2.2.1 r hr).ne
  have hi := (subordinatorTailIntegrabilityV1 P Y death d Pi Phi hKilled hTriplet
    hLaplaceLaw hFiniteMean).1
  have h := positiveJointTailRenewalLimitV1 (U 0) Pi (∫ w, Y 1 w ∂P) a b
    hPositiveMean ha hb hfinite hBlackwell hfin hi
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
  rw [unkilledPositiveJointTailMapV1 P Y Yleft death d Pi Phi U hKilled hTriplet
    hLaplaceLaw hLeft hPotential x a b hx ha hb
    (unkilledPassageAlmostSureV1 P Y death hKilled hFiniteMean hPositiveMean x)
    (unkilledPassagePairAEMeasurablePositiveV1 P Y Yleft death hKilled hLeft
      hFiniteMean hPositiveMean x hx)]
