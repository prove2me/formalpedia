-- Prove2me | solution 1 for Kyprianou.Ch05.dynkinLampertiWeakLimitFromPotentialTailsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:49:28.449256+00:00
-- url     : https://prove2.me/submissions/68719daf-90d2-49d7-b0f4-42b17a45a4f3

import Theorems.hex_7d.hex_66.Thm_Kyprianou_Ch05_finiteScaledPassageProbabilityFamilyV1
import Theorems.hex_de.hex_50.Thm_Kyprianou_Ch05_unkilledPassageAEFromPositiveLaplaceV1
import Theorems.hex_72.hex_c8.Thm_Kyprianou_Ch05_unkilledFinitePassagePairAEMeasurableV1
import Theorems.hex_7e.hex_17.Thm_Kyprianou_Ch05_killedPotential_laplaceTransform
import Theorems.hex_fe.hex_d6.Thm_Kyprianou_Ch05_normalisedPotentialTailIntegralLimitV1
import Theorems.hex_f1.hex_82.Thm_Kyprianou_Ch05_finiteScaledUpperTailRectangleV1
import Theorems.hex_73.hex_43.Thm_Kyprianou_Ch05_normalisedTailRectangleIntegralV1
import Theorems.hex_f0.hex_70.Thm_Kyprianou_Ch05_dynkinLampertiReferenceRectangleV1
import Theorems.hex_c3.hex_5b.Thm_Kyprianou_Ch05_upperTailToFiniteRectangleLimitV1
import Theorems.hex_4f.hex_69.Thm_Kyprianou_Ch05_dynkinLampertiDensityProbabilityV1
import Theorems.hex_b6.hex_9c.Thm_Kyprianou_Ch05_dynkinLampertiFullOpenSupportV1
import Theorems.hex_a3.hex_32.Thm_Kyprianou_Ch05_interiorStripRectangleWeakLimitV1
import Theorems.hex_55.hex_c0.Thm_Kyprianou_Ch05_dynkinLampertiDensityTestIntegralV1
import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05
/-- Dynkin-Lamperti weak convergence from the potential and Levy tail asymptotics. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (l : Filter Real) [l.IsCountablyGenerated]
    (alpha : Real) (ha : 0 < alpha) (hb : alpha < 1)
    (hp : ∀ᶠ x in l, 0 < x)
    (hPhi : ∀ t : Real, 0 < t → 0 < Phi t)
    (hCum : ∀ r : Real, 0 < r → Tendsto
      (fun x => ((U 0) (Icc 0 (r*x))).toReal*Phi (1/x)) l
      (nhds (r^alpha/Real.Gamma (1+alpha))))
    (hTail : ∀ r : Real, 0 < r → Tendsto
      (fun x => (Pi (Ioi (r*x))).toReal/Phi (1/x)) l
      (nhds (r^(-alpha)/Real.Gamma (1-alpha)))) :
    ∀ f : Real × Real → Real, IsBoundedContinuousTest f →
      Tendsto (fun x => scaledPassageTestExpectation P Y Yleft death x f)
        l (nhds (dynkinLampertiTestIntegral alpha f)) := by
  obtain ⟨M,hM⟩ := finiteScaledPassageProbabilityFamilyV1 P Y Yleft death Phi
    hKilled hLaplaceLaw hLeft (hPhi 1 zero_lt_one)
  let D := (((volume.restrict (Ioi (0 : Real))).prod
      (volume.restrict (Ioc (0 : Real) 1))).withDensity
      (fun p : Real × Real => ENNReal.ofReal (dynkinLampertiDensity alpha p.1 p.2)))
  let R : ProbabilityMeasure (Real × Real) :=
    ⟨D,dynkinLampertiDensityProbabilityV1 alpha ha hb⟩
  have hk : ∀ᶠ x in l, 0 < x ∧ 0 < Phi (1/x) :=
    hp.mono (fun x hx => ⟨hx,hPhi _ (one_div_pos.mpr hx)⟩)
  have hfin (t : Real) (ht : 0 < t) : positiveLaplace (U 0) t < ⊤ := by
    unfold positiveLaplace
    rw [killedPotential_laplaceTransform P Y death 0 d Pi Phi hKilled hTriplet
      (by simpa only [sub_zero] using hLaplaceLaw) U hPotential 0 le_rfl t ht.le,
      zero_add]
    exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (hPhi t ht))
  have hupper (a b c : Real) (hA : 0 < a) (hB : 0 < b) (hbc : b < c) (hc : c < 1) :
      Tendsto (fun x => ((M x : Measure (Real × Real)) (Ioi a ×ˢ Ico b c)).toReal)
        l (nhds (((R : Measure (Real × Real)) (Ioi a ×ˢ Ico b c)).toReal)) := by
    have hh := normalisedPotentialTailIntegralLimitV1 (U 0) Pi
      (fun x => Phi (1/x)) l alpha a b c ha hb hA hB hbc hc hk hfin
      hTriplet.2.2.2.1 hCum hTail
    rw [← dynkinLampertiReferenceRectangleV1 alpha a b c ha hb hA hB hbc hc] at hh
    apply hh.congr'
    filter_upwards [hk] with x hx
    rw [(hM x hx.1).1]
    have hF := unkilledPassageAEFromPositiveLaplaceV1 P Y death Phi hKilled hLaplaceLaw
      (hPhi 1 zero_lt_one) x
    have hmeas := unkilledFinitePassagePairAEMeasurableV1 P Y Yleft death hKilled hLeft
      x hx.1 hF
    rw [finiteScaledUpperTailRectangleV1 P Y Yleft death d Pi Phi U hKilled hTriplet
      hLaplaceLaw hLeft hPotential x a b c hx.1 hA hB hbc hc hF hmeas]
    exact (normalisedTailRectangleIntegralV1 (U 0) Pi x a b c (Phi (1/x))
      hx.1 hA hB hbc hc hx.2 hTriplet.2.2.2.1).symm
  have hweak : Tendsto M l (nhds R) :=
    interiorStripRectangleWeakLimitV1 l M R (dynkinLampertiFullOpenSupportV1 alpha)
      (fun a A b c ha hAA hb hbc hc => upperTailToFiniteRectangleLimitV1 l M R a A b c hAA
        (hupper a b c ha hb hbc hc) (hupper A b c (ha.trans hAA) hb hbc hc))
  intro f hf
  obtain ⟨C,hC,hbnd⟩ := hf.2
  let g := BoundedContinuousFunction.ofNormedAddCommGroup f hf.1 C
    (fun z => by simpa only [Real.norm_eq_abs] using hbnd z)
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) g
  change Tendsto (fun x => ∫ z, f z ∂(M x : Measure (Real × Real))) l
    (nhds (∫ z, f z ∂D)) at h
  rw [dynkinLampertiDensityTestIntegralV1 alpha ha hb f hf] at h
  apply h.congr'
  filter_upwards [hp] with x hx
  exact (hM x hx).2 f hf
