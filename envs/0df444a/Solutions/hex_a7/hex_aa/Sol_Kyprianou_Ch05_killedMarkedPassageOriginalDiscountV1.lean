-- Prove2me | solution 1 for Kyprianou.Ch05.killedMarkedPassageOriginalDiscountV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:01:33.532967+00:00
-- url     : https://prove2.me/submissions/23d2e68f-54dd-4c2c-a317-3af1a7a99e4b

import Theorems.hex_14.hex_d6.Thm_Kyprianou_Ch05_killedPassageMarkedDiscountKernelV1
import Theorems.hex_d6.hex_d7.Thm_Kyprianou_Ch02_cadlagWholePathAEMeasurableOfCoordinatesV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- The marked killed-passage mass equals the pathwise discount integral on the original space when the un-killed lower passage is almost surely finite. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta)
    (T : ℝ × (NNReal → ℝ) → ENNReal) (hTm : Measurable T)
    (hT : ∀ x f, 0 < x → Monotone f → f 0 = 0 →
      T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t}))
    (E : (NNReal → ℝ) × NNReal → ℝ) (hEm : Measurable E)
    (hE : ∀ f : NNReal → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) → ∀ t, E (f,t) = f t)
    (r : ℝ) (hr : 0 < r) (B : Set ℝ) (hB : MeasurableSet B)
    (hfin : ∀ᵐ w ∂P, T (r,fun t => Y t w) ≠ ⊤) :
    let s := fun w => (T (r,fun t => Y t w)).toNNReal
    P {w | PassageFinite Y death r w ∧ Y (passageFiniteTime Y death r w) w ∈ B} =
      ∫⁻ w, if Y (s w) w ∈ B then ENNReal.ofReal (Real.exp (-eta*(s w : ℝ))) else 0 ∂P := by
  dsimp only
  let W : Omega → (NNReal → ℝ) := fun w t => Y t w
  have hW : AEMeasurable W P :=
    Kyprianou.Ch02.cadlagWholePathAEMeasurableOfCoordinatesV1 P Y hKilled.1.1.cadlag_ae
      (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hKilled.1.1)
  let Tr : (NNReal → ℝ) → ENNReal := fun f => T (r,f)
  have hTr : Measurable Tr := hTm.comp (measurable_const.prodMk measurable_id)
  let F : (NNReal → ℝ) → ENNReal := fun f =>
    if E (f,(Tr f).toNNReal) ∈ B ∧ Tr f ≠ ⊤ then
      ENNReal.ofReal (Real.exp (-eta*(Tr f).toReal)) else 0
  have hF : Measurable F := by
    apply Measurable.ite
    · exact (hB.preimage (hEm.comp (measurable_id.prodMk
        (ENNReal.measurable_toNNReal.comp hTr)))).inter
        (measurableSet_eq_fun hTr measurable_const).compl
    · fun_prop
    · exact measurable_const
  change _ = _
  rw [killedPassageMarkedDiscountKernelV1 P Y death eta hKilled T hTm hT E hEm hE r hr B hB]
  change (∫⁻ f, F f ∂(P.map W)) = _
  rw [lintegral_map' hF.aemeasurable hW]
  apply lintegral_congr_ae
  filter_upwards [hfin,hKilled.1.1.cadlag_ae] with w hw hc
  dsimp [F,Tr,W]
  rw [hE (W w) (fun t => (hc t).1)]
  simp [W,hw,ENNReal.coe_toNNReal_eq_toReal]
