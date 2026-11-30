-- Prove2me | solution 1 for Kyprianou.Ch05.killedPathClockFiniteTieNullV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:51:01.594418+00:00
-- url     : https://prove2.me/submissions/b97a6456-27df-4aed-9a94-b426002041f3

import Theorems.hex_94.hex_53.Thm_Kyprianou_Ch05_killedDeathFiniteAtomNullV1
import Theorems.hex_d6.hex_d7.Thm_Kyprianou_Ch02_cadlagWholePathAEMeasurableOfCoordinatesV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- The measurable joint law of the entire path and the independent death clock is a product. Every finite-clock equality section is a null singleton of the death law. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta)
    (T : (NNReal → ℝ) → ENNReal) (hT : Measurable T) :
    P {w | T (fun t => Y t w) ≠ ⊤ ∧
      T (fun t => Y t w) = (death w : ENNReal)} = 0 := by
  let W : Omega → (NNReal → ℝ) := fun w t => Y t w
  have hW : AEMeasurable W P :=
    Kyprianou.Ch02.cadlagWholePathAEMeasurableOfCoordinatesV1 P Y hKilled.1.1.cadlag_ae
      (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hKilled.1.1)
  have hd : Measurable death := hKilled.2.2.1
  letI : IsProbabilityMeasure (P.map death) := Measure.isProbabilityMeasure_map hd.aemeasurable
  have hi : IndepFun death W P := hKilled.2.2.2.2.2
  have hmap := hi.symm.map_prod_eq_prod_map_map hW hd.aemeasurable
  let E : Set ((NNReal → ℝ) × WithTop NNReal) :=
    {z | T z.1 ≠ ⊤ ∧ T z.1 = (z.2 : ENNReal)}
  have hE : MeasurableSet E :=
    ((measurableSet_eq_fun (hT.comp measurable_fst) measurable_const).compl).inter
      (measurableSet_eq_fun (hT.comp measurable_fst) (by fun_prop))
  change P ((fun w => (W w,death w)) ⁻¹' E) = 0
  rw [← Measure.map_apply_of_aemeasurable (hW.prodMk hd.aemeasurable) hE,hmap]
  apply Measure.measure_prod_null_of_ae_null hE
  apply Filter.Eventually.of_forall
  intro f
  change (P.map death) (Prod.mk f ⁻¹' E) = 0
  by_cases ht : T f = ⊤
  · have he : Prod.mk f ⁻¹' E = ∅ := by ext e; simp [E,ht]
    rw [he,measure_empty]
  · let u := (T f).toNNReal
    have hc : (u : ENNReal) = T f := ENNReal.coe_toNNReal ht
    have he : Prod.mk f ⁻¹' E = ({(u : WithTop NNReal)} : Set (WithTop NNReal)) := by
      ext e
      change (T f ≠ ⊤ ∧ T f = (e : ENNReal)) ↔ e = (u : WithTop NNReal)
      rw [← hc]
      simp only [ENNReal.coe_ne_top,ne_eq,not_false_eq_true,true_and]
      exact eq_comm
    rw [he,Measure.map_apply hd (measurableSet_singleton _)]
    exact killedDeathFiniteAtomNullV1 P Y death eta hKilled u

