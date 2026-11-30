-- Prove2me | solution 2 for Kyprianou.Ch05.finiteMeanPassageJointWeakLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T13:18:17.986479+00:00
-- url     : https://prove2.me/submissions/0ec80050-5291-4fdf-8105-e4b598f25b2a

import Theorems.hex_7f.hex_3e.Thm_Kyprianou_Ch05_finiteMeanCreepingProbabilityLimit
import Theorems.hex_f9.hex_64.Thm_Kyprianou_Ch05_finiteUnscaledPassageProbabilityFamilyV1
import Theorems.hex_48.hex_87.Thm_Kyprianou_Ch05_limitingPassageProbabilityPackageV1
import Theorems.hex_75.hex_a3.Thm_Kyprianou_Ch05_limitingJumpMeasureMassSupportV1
import Theorems.hex_e0.hex_38.Thm_Kyprianou_Ch05_limitingJumpMeasureIntegralV1
import Theorems.hex_38.hex_d6.Thm_Kyprianou_Ch05_limitingJumpMeasureRealTailV1
import Theorems.hex_55.hex_2a.Thm_Kyprianou_Ch05_unkilledPositiveJointTailLimitV1
import Theorems.hex_08.hex_e9.Thm_Kyprianou_Ch05_unkilledPassageOriginMassLimitV1
import Theorems.hex_e1.hex_a5.Thm_Kyprianou_Ch05_positiveJointRectangleLimitV1
import Theorems.hex_d3.hex_1c.Thm_Kyprianou_Ch05_positiveQuadrantAtomWeakLimitV1
import Theorems.hex_a1.hex_2b.Thm_Kyprianou_Ch05_subordinatorFiniteMeanJumpMomentV1
import Theorems.hex_c3.hex_fe.Thm_Kyprianou_Ch05_killedSubordinatorPositiveLevyMeasureV1
import Theorems.hex_d3.hex_78.Thm_Kyprianou_Ch05_positiveTailFiniteFromLevyIntegrabilityV1
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Assemble the complete finite-mean passage limit from verified component lemmas. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (U : Real → Measure Real)
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hFiniteMean : Integrable (Y (1 : NNReal)) P)
    (hPositiveMean : 0 < ∫ omega, Y 1 omega ∂P)
    (hNonLattice : NonLatticeMeasure (U 0)) :
  let mu : Real := ∫ omega, Y 1 omega ∂P
  ((∀ f : Real × Real → Real, IsBoundedContinuousTest f →
     Tendsto
       (fun x : Real => passageTestExpectation P Y Yleft death x f)
       atTop
       (nhds
         (d / mu * f (0,0) +
           (1 / mu) *
             (∫ y in Set.Ici (0 : Real),
                ∫ z in Set.Ioi y, f (z-y,y) ∂Pi ∂volume)))) ∧
   (Tendsto (fun x : Real => creepingProbability P Y death x)
     atTop (nhds (d / mu))))
 := by
  constructor
  · classical
    let mu : Real := ∫ w, Y 1 w ∂P
    let _ : SigmaFinite Pi := (killedSubordinatorPositiveLevyMeasureV1 0 d Pi Phi hTriplet).sigmaFinite
    let C : Set (Real × Real) := {p | 0 < p.1 ∧ p.1 < p.2}
    let T : Real × Real → Real × Real := fun p => (p.2-p.1,p.1)
    let J := Measure.map T ((volume.prod Pi).restrict C)
    have hT : Measurable T := by dsimp [T]; fun_prop
    obtain ⟨hJmass,hJsupport⟩ := limitingJumpMeasureMassSupportV1 Pi
    change J univ = _ at hJmass
    have hMean := subordinatorFiniteMeanJumpMomentV1 P Y death d Pi Phi
      hKilled hTriplet hLaplaceLaw hFiniteMean
    rw [← hJmass] at hMean
    have hMass : (volume.prod Pi) C < ⊤ := by
      have hfin : J univ < ⊤ := calc
        J univ ≤ ENNReal.ofReal d + J univ := le_add_left le_rfl
        _ = ENNReal.ofReal mu := hMean.symm
        _ < ⊤ := ENNReal.ofReal_lt_top
      simpa only [J,Measure.map_apply hT MeasurableSet.univ,preimage_univ,
        Measure.restrict_apply_univ] using hfin
    obtain ⟨R,hRsup,hRatom,hRtail,hRint⟩ :=
      limitingPassageProbabilityPackageV1 J d mu hTriplet.2.1 hPositiveMean hMean hJsupport
    obtain ⟨M,hM⟩ := finiteUnscaledPassageProbabilityFamilyV1 P Y Yleft death
      hKilled hLeft hFiniteMean hPositiveMean
    have hfin (r : Real) (hr : 0 < r) : Pi (Ioi r) < ⊤ :=
      positiveTailFiniteFromLevyIntegrabilityV1 Pi hTriplet.2.2.2.1 r hr
    have hJT (a b : Real) (ha : 0 < a) (hb : 0 ≤ b) :
        (J (Ioi a ×ˢ Ioi b)).toReal =
          ∫ y in Ici (0 : Real), (if b < y then (Pi (Ioi (a+y))).toReal else 0) ∂volume := by
      exact limitingJumpMeasureRealTailV1 Pi a b ha hb hfin
    have hTail (a b : Real) (ha : 0 < a) (hb : 0 ≤ b) :
        Tendsto (fun x => ((M x : Measure (Real × Real)) (Ioi a ×ˢ Ioi b)).toReal)
          atTop (nhds (((R : Measure (Real × Real)) (Ioi a ×ˢ Ioi b)).toReal)) := by
      rw [hRtail a b ha hb,hJT a b ha hb]
      apply (unkilledPositiveJointTailLimitV1 P Y Yleft death d Pi Phi U hKilled
        hTriplet hLaplaceLaw hLeft hPotential hFiniteMean hPositiveMean hNonLattice a b ha hb).congr'
      filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
      rw [(hM x hx).1]
    have hAtom : Tendsto (fun x => M x {(0,0)}) atTop (nhds (R {(0,0)})) := by
      apply NNReal.tendsto_coe.mp
      change Tendsto (fun x => ((M x : Measure (Real × Real)) {(0,0)}).toReal) atTop
        (nhds (((R : Measure (Real × Real)) {(0,0)}).toReal))
      rw [hRatom]
      apply (unkilledPassageOriginMassLimitV1 P Y Yleft death d Pi Phi hKilled
        hTriplet hLaplaceLaw hLeft U hPotential hFiniteMean hPositiveMean hNonLattice).congr'
      filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
      rw [(hM x hx).1]
    have hRect (a A b B : Real) (ha : 0 < a) (hAA : a < A) (hb : 0 < b) (hBB : b < B) :
        Tendsto (fun x => M x (Ioc a A ×ˢ Ioc b B)) atTop (nhds (R (Ioc a A ×ˢ Ioc b B))) := by
      apply NNReal.tendsto_coe.mp
      exact positiveJointRectangleLimitV1 atTop (fun x => (M x : Measure (Real × Real))) R
        (Eventually.of_forall fun _ => inferInstance) hTail a A b B ha hAA hb.le hBB
    have hw := positiveQuadrantAtomWeakLimitV1 atTop M R hRsup hAtom hRect
    intro f hf
    obtain ⟨K,hK,hB⟩ := hf.2
    let F : BoundedContinuousFunction (Real × Real) Real := BoundedContinuousFunction.mkOfBound ⟨f,hf.1⟩ (K+K)
      (fun x y => by
        change dist (f x) (f y) ≤ K+K
        rw [Real.dist_eq]
        exact (abs_sub _ _).trans (add_le_add (hB x) (hB y)))
    have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw F
    change Tendsto (fun x => ∫ z, f z ∂(M x : Measure (Real × Real))) atTop
      (nhds (∫ z, f z ∂(R : Measure (Real × Real)))) at h
    rw [hRint f hf,limitingJumpMeasureIntegralV1 Pi hMass f hf] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
    exact (hM x hx).2 f hf
  · exact finiteMeanCreepingProbabilityLimit P Y Yleft death d Pi Phi hKilled hTriplet
      hLaplaceLaw hLeft U hPotential hFiniteMean hPositiveMean hNonLattice
