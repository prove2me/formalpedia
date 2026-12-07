-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.residual_exponential_product_after_path_clock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:20:11.431021+00:00
-- url     : https://prove2.me/submissions/8260efc2-6dc5-40da-a206-43607756e674

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

private theorem memorylessOnSurvivingPositiveMass
    (E : Measure Mass) [IsProbabilityMeasure E] (q a : Time)
    (hE : Killing.HasExponentialKilling E id q) :
    (E.restrict (Ioi (a : Mass))).map (fun z => z - (a : Mass)) =
      (ENNReal.ofReal (Real.exp (-((q : ℝ)*(a : ℝ))))) • E := by
  let L := (E.restrict (Ioi (a : Mass))).map (fun z => z - (a : Mass))
  let K (t : Time) := ENNReal.ofReal (Real.exp (-((q : ℝ)*(t : ℝ))))
  let R := K a • E
  have hm : Measurable (fun z : Mass => z - (a : Mass)) := (ENNReal.continuous_sub_right _).measurable
  haveI : IsFiniteMeasure L := inferInstanceAs (IsFiniteMeasure ((E.restrict _).map _))
  haveI : IsFiniteMeasure R := E.smul_finite ENNReal.ofReal_ne_top
  have hK (s t : Time) : K (s+t) = K s * K t := by
    unfold K
    rw [NNReal.coe_add,mul_add,neg_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hTotal : L univ = R univ := by
    change ((E.restrict (Ioi (a : Mass))).map _ ) univ = (K a • E) univ
    rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    exact hE a
  have hTail (t : Mass) : L (Ioi t) = R (Ioi t) := by
    by_cases ht : t = ⊤
    · simp [ht]
    lift t to Time using ht
    have hSet : ((fun z : Mass => z - (a : Mass)) ⁻¹' Ioi (t : Mass)) ∩ Ioi (a : Mass) =
        Ioi (↑(a+t) : Mass) := by
      ext z
      have hz : (t : Mass) < z - (a : Mass) ↔ ((a+t : Time) : Mass) < z := by
        rw [← not_le,tsub_le_iff_right,ENNReal.coe_add,add_comm]
        exact not_le
      exact ⟨fun h => hz.1 h.1,fun h =>
        ⟨hz.2 h,(ENNReal.coe_le_coe.mpr (le_add_of_nonneg_right zero_le)).trans_lt h⟩⟩
    change ((E.restrict (Ioi (a : Mass))).map _ ) (Ioi (t : Mass)) = (K a • E) (Ioi (t : Mass))
    rw [Measure.map_apply hm measurableSet_Ioi,Measure.restrict_apply (hm measurableSet_Ioi),hSet,
      Measure.smul_apply,smul_eq_mul]
    exact (hE (a+t)).trans ((hK a t).trans (congrArg (fun z => K a*z) (hE t).symm))
  apply Measure.ext_of_Iic
  intro t
  rw [← compl_Ioi,measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _),hTotal,hTail]

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (E : Measure Mass) [IsProbabilityMeasure E] (q : Time)
    (hE : Killing.HasExponentialKilling E id q)
    (a : Ω → Time) (ha : Measurable a) :
    ((P.prod E).restrict {w : Ω × Mass | (a w.1 : Mass) < w.2}).map
      (fun w => (w.1, w.2 - (a w.1 : Mass))) =
      (P.withDensity (fun w => ENNReal.ofReal (Real.exp (-((q : ℝ)*(a w : ℝ)))))).prod E := by
  let S := {w : Ω × Mass | (a w.1 : Mass) < w.2}
  let F (w : Ω × Mass) := (w.1,w.2 - (a w.1 : Mass))
  let K (w : Ω) := ENNReal.ofReal (Real.exp (-((q : ℝ)*(a w : ℝ))))
  have hK : Measurable K := by unfold K; fun_prop
  have ha' : Measurable (fun w : Ω × Mass => (a w.1 : Mass)) :=
    ENNReal.continuous_coe.measurable.comp (ha.comp measurable_fst)
  have hS : MeasurableSet S := measurableSet_lt ha' measurable_snd
  have hF : Measurable F := measurable_fst.prodMk (measurable_snd.sub ha')
  change ((P.prod E).restrict S).map F = (P.withDensity K).prod E
  ext B hB
  rw [Measure.map_apply hF hB,Measure.restrict_apply (hF hB),
    Measure.prod_apply ((hF hB).inter hS),Measure.prod_apply hB,
    lintegral_withDensity_eq_lintegral_mul _ hK (measurable_measure_prodMk_left hB)]
  apply lintegral_congr
  intro w
  let H := Prod.mk w ⁻¹' B
  have hH : MeasurableSet H := measurable_prodMk_left hB
  have hEval := congrArg (fun μ : Measure Mass => μ H)
    (memorylessOnSurvivingPositiveMass E q (a w) hE)
  have hm : Measurable (fun z : Mass => z - (a w : Mass)) := (ENNReal.continuous_sub_right _).measurable
  rw [Measure.map_apply hm hH,Measure.restrict_apply (hm hH),Measure.smul_apply,smul_eq_mul] at hEval
  exact hEval
