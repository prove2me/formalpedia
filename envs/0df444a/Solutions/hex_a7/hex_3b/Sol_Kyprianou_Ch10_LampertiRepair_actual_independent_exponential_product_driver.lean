-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_independent_exponential_product_driver
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:01:01.555851+00:00
-- url     : https://prove2.me/submissions/427b5317-8ba4-44ae-9065-dd577720c636

import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Theorems.hex_c5.hex_3d.Thm_Kyprianou_Ch10_LampertiRepair_indep_fun_of_marginal_pullback

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω ξ : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    (D : Levy.PositiveJumpPaths Ω) (hD : Levy.HasLevyLaw D)
    (Q : Measure ξ) [IsProbabilityMeasure Q] (κ : ξ → Mass) (hκ : Measurable κ)
    (T : Mechanism.Parameters) (hK : Killing.HasExponentialKilling Q κ T.killing)
    (hRaw : ∀ t q : Time,
      (∫⁻ w, ENNReal.ofReal (Real.exp (-((q : ℝ) * D.path t w))) ∂D.law 0) =
        ENNReal.ofReal (Real.exp ((t : ℝ) * (Mechanism.psi T q + (T.killing : ℝ))))) :
    ∃ X : Levy.PositiveJumpPaths (Ω × ξ),
      (∀ x, X.law x = (D.law x).prod Q) ∧
      (∀ t p, X.path t p = D.path t p.1) ∧
      Levy.HasLevyLaw X ∧ IndependentKilling X (κ ∘ Prod.snd) ∧
      HasKilledLaplaceExponent X (κ ∘ Prod.snd) T ∧
      ∀ x : ℝ, Killing.HasExponentialKilling (X.law x) (κ ∘ Prod.snd) T.killing := by
  let P (x : ℝ) := (D.law x).prod Q
  have Pprob (x : ℝ) : IsProbabilityMeasure (P x) := by
    letI := D.probability x
    exact inferInstance
  have hP (x : ℝ) : (P x).map Prod.fst = D.law x := by
    simp [P, Measure.map_fst_prod]
  have hInit (x : ℝ) : P x {w | D.path 0 w.1 = x} = 1 := by
    calc
      _ = ((P x).map Prod.fst) {w | D.path 0 w = x} :=
        (Measure.map_apply measurable_fst (D.coordinate_measurable 0 (measurableSet_singleton x))).symm
      _ = _ := by rw [hP x]; exact D.initial x
  let X : Levy.PositiveJumpPaths (Ω × ξ) :=
    ⟨fun t => D.path t ∘ Prod.fst, fun t => D.leftLimit t ∘ Prod.fst,
      P,Pprob,fun t => (D.coordinate_measurable t).comp measurable_fst,hInit,
      fun p t ht => D.left_limit_correct p.1 t ht,fun p t ht => D.no_negative_jump p.1 t ht⟩
  have hMap (x : ℝ) {S : Type} [MeasurableSpace S] (f : Ω → S) (hf : Measurable f) :
      (P x).map (f ∘ Prod.fst) = (D.law x).map f := by
    rw [← Measure.map_map hf measurable_fst,hP]
  refine ⟨X,fun _ => rfl,fun _ _ => rfl,⟨fun p t => hD.1 p.1 t,?_,?_⟩,?_,?_,?_⟩
  · intro x s t
    let f (z : Ω) := D.path (s+t) z-D.path s z
    have hf : Measurable f := (D.coordinate_measurable _).sub (D.coordinate_measurable _)
    change (P x).map (f ∘ Prod.fst) = (P 0).map (D.path t ∘ Prod.fst)
    exact (hMap x f hf).trans ((hD.2.1 x s t).trans
      (hMap 0 (D.path t) (D.coordinate_measurable t)).symm)
  · intro x s t
    letI := Pprob x
    letI := D.probability x
    let f (z : Ω) (r : {r : Time // r ≤ s}) := D.path r.1 z
    let g (z : Ω) := D.path (s+t) z-D.path s z
    change IndepFun (f ∘ Prod.fst) (g ∘ Prod.fst) (P x)
    exact Kyprianou.Ch10.LampertiRepair.indep_fun_of_marginal_pullback (P x) (D.law x) Prod.fst measurable_fst (hP x) f g
      (measurable_pi_lambda _ fun _ => D.coordinate_measurable _)
      ((D.coordinate_measurable _).sub (D.coordinate_measurable _)) (hD.2.2 x s t)
  · intro x
    letI := D.probability x
    let f (w : Ω) (r : Time) := D.path r w
    change IndepFun (κ ∘ Prod.snd) (f ∘ Prod.fst) (P x)
    exact (indepFun_prod (measurable_pi_lambda _ D.coordinate_measurable : Measurable f) hκ).symm
  · intro x t q
    letI := D.probability x
    let f (z : ℝ) : Mass := ENNReal.ofReal (Real.exp (-((q : ℝ) * z)))
    let g (w : Ω) := D.path t w - x
    let e (z : ξ) : Mass := if (t : Mass) < κ z then 1 else 0
    have hf : Measurable f := ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp ((measurable_const.mul measurable_id).neg))
    have hg : Measurable g := (D.coordinate_measurable _).sub_const _
    have he : Measurable e := measurable_const.piecewise
      (measurableSet_lt measurable_const hκ) measurable_const
    have hStart : ∀ᵐ w ∂D.law x, D.path 0 w = x :=
      (mem_ae_iff_prob_eq_one ((D.coordinate_measurable 0) (measurableSet_singleton _))).mpr (D.initial _)
    have hL : (D.law x).map g = (D.law 0).map (D.path t) := by
      have hEq : g =ᵐ[D.law x] fun w => D.path t w - D.path 0 w :=
        hStart.mono fun w h => by simp [g,h]
      exact (Measure.map_congr hEq).trans (by simpa only [zero_add] using hD.2.1 x 0 t)
    have hL' : (∫⁻ w,f (g w) ∂D.law x) =
        ENNReal.ofReal (Real.exp ((t : ℝ) * (Mechanism.psi T q + (T.killing : ℝ)))) := by
      rw [← lintegral_map hf hg,hL,lintegral_map hf (D.coordinate_measurable t)]
      exact hRaw t q
    have eJ : (∫⁻ z,e z ∂Q) = ENNReal.ofReal (Real.exp (-((T.killing : ℝ) * (t : ℝ)))) := by
      have ee : e = {z | (t : Mass) < κ z}.indicator (fun _ => 1) := by
        funext z
        by_cases H : (t : Mass) < κ z <;> simp [e,Set.indicator,H]
      rw [ee,lintegral_indicator (measurableSet_lt measurable_const hκ),
        lintegral_const, Measure.restrict_apply_univ,one_mul,hK t]
    have heq (p : Ω × ξ) :
        (if (t : Mass) < κ p.2 then f (g p.1) else 0) = f (g p.1) * e p.2 := by
      by_cases H : (t : Mass) < κ p.2 <;> simp [e,H]
    change (∫⁻ p, (if (t : Mass) < κ p.2 then f (g p.1) else 0) ∂P x) = _
    simp_rw [heq]
    have H := lintegral_prod_mul (μ := D.law x) (ν := Q) (hf.comp hg).aemeasurable he.aemeasurable
    change (∫⁻ p, f (g p.1) * e p.2 ∂P x) = _
    rw [show (∫⁻ p, f (g p.1) * e p.2 ∂P x) = _ from H,Function.comp_def,
      hL',eJ,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    congr 2
    ring
  · intro x t
    change P x {p | (t : Mass) < κ p.2} = _
    rw [show P x = _ from rfl,show {p : Ω × ξ | (t : Mass) < κ p.2} =
      Set.univ ×ˢ {z | (t : Mass) < κ z} from by ext p; simp,Measure.prod_prod]
    letI := D.probability x
    rw [measure_univ,one_mul,hK t]
