-- Prove2me | solution 1 for Kyprianou.Ch05.creepingDiscountKernelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:53:33.310378+00:00
-- url     : https://prove2.me/submissions/4e13664f-5e82-4e7e-ab2f-e505a053e33b

import Theorems.hex_14.hex_d6.Thm_Kyprianou_Ch05_killedPassageMarkedDiscountKernelV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- The joint positive-level exact-hitting discount kernel is measurable and integrates to the killed creeping probability. -/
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
    (hE : ∀ f : NNReal → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
      ∀ t, E (f,t) = f t) :
    ∃ K : ℝ × (NNReal → ℝ) → ENNReal, Measurable K ∧
      (∀ x f, K (x,f) = if 0 < x ∧ T (x,f) ≠ ⊤ ∧ E (f,(T (x,f)).toNNReal) = x
        then ENNReal.ofReal (Real.exp (-eta*(T (x,f)).toReal)) else 0) ∧
      (∀ x : ℝ, 0 < x → (∫⁻ f, K (x,f) ∂(P.map (fun w t => Y t w))) =
        ENNReal.ofReal (creepingProbability P Y death x)) := by
  classical
  let K : ℝ × (NNReal → ℝ) → ENNReal := fun z =>
    if 0 < z.1 ∧ T z ≠ ⊤ ∧ E (z.2,(T z).toNNReal) = z.1
      then ENNReal.ofReal (Real.exp (-eta*(T z).toReal)) else 0
  have hK : Measurable K := by
    apply Measurable.ite
    · exact (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_eq_fun hTm measurable_const).compl.inter
        (measurableSet_eq_fun (hEm.comp (measurable_snd.prodMk
          (ENNReal.measurable_toNNReal.comp hTm))) measurable_fst))
    · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (ENNReal.measurable_toReal.comp hTm)))
    · exact measurable_const
  refine ⟨K,hK,fun x f => rfl,?_⟩
  intro x hx
  have h := killedPassageMarkedDiscountKernelV1 P Y death eta hKilled T hTm hT E hEm hE
    x hx {x} (measurableSet_singleton x)
  have he : P {w | PassageFinite Y death x w ∧
      Y (passageFiniteTime Y death x w) w ∈ ({x} : Set ℝ)} =
      ENNReal.ofReal (creepingProbability P Y death x) := by
    unfold creepingProbability passageOvershoot
    rw [ENNReal.ofReal_toReal (measure_ne_top P _)]
    congr 1
    ext w
    simp [sub_eq_zero]
  rw [← he,h]
  apply lintegral_congr
  intro f
  simp [K,hx,and_comm]
