-- Prove2me | solution 1 for Kyprianou.Ch05.subordinatorTailIntegrabilityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:47:09.665461+00:00
-- url     : https://prove2.me/submissions/0f3b517c-d5a2-4a81-b1ac-53e4aa96b931

import Theorems.hex_a1.hex_2b.Thm_Kyprianou_Ch05_subordinatorFiniteMeanJumpMomentV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hFiniteMean : Integrable (Y (1 : NNReal)) P) :
    IntegrableOn (fun y : Real => (Pi (Ioi y)).toReal) (Ici 0) volume ∧
      ∀ᵐ y ∂volume.restrict (Ici (0 : Real)), Pi (Ioi y) < ⊤ := by
  have hs : ∀ᵐ z ∂Pi, z ∈ Ioi (0 : Real) := by
    rw [ae_iff]
    have he : {z : Real | ¬ z ∈ Ioi (0 : Real)} = Iic 0 := by ext z; simp
    rw [he]
    exact hTriplet.2.2.1
  have hn : 0 ≤ᵐ[Pi] (fun z : Real => z) := hs.mono fun z hz => le_of_lt hz
  have hm := subordinatorFiniteMeanJumpMomentV1 P Y death d Pi Phi
    hKilled hTriplet hLaplaceLaw hFiniteMean
  have hfin : ENNReal.ofReal d + (∫⁻ z in Ioi (0 : Real), ENNReal.ofReal z ∂Pi) ≠ ⊤ := by
    rw [← hm]
    exact ENNReal.ofReal_ne_top
  have hfirst := (ENNReal.add_ne_top.mp hfin).2
  rw [Measure.restrict_eq_self_of_ae_mem hs] at hfirst
  have ht : Measurable (fun y : Real => Pi (Ioi y)) :=
    Antitone.measurable (fun a b hab => measure_mono (Ioi_subset_Ioi hab))
  have htl : (∫⁻ y in Ioi (0 : Real), Pi (Ioi y) ∂volume) ≠ ⊤ := by
    have hLC := lintegral_eq_lintegral_meas_lt Pi (f := fun z : Real => z)
      hn measurable_id.aemeasurable
    change (∫⁻ y in Ioi (0 : Real), Pi {a : Real | y < a} ∂volume) ≠ ⊤
    exact hLC ▸ hfirst
  have hi : IntegrableOn (fun y : Real => (Pi (Ioi y)).toReal) (Ioi 0) volume :=
    integrable_toReal_of_lintegral_ne_top ht.aemeasurable htl
  have hr : volume.restrict (Ioi (0 : Real)) = volume.restrict (Ici (0 : Real)) :=
    Measure.restrict_congr_set Ioi_ae_eq_Ici
  change Integrable (fun y : Real => (Pi (Ioi y)).toReal)
    (volume.restrict (Ici (0 : Real))) ∧ _
  rw [← hr]
  exact ⟨hi, ae_lt_top ht htl⟩
