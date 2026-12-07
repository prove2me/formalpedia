-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.restored_path_retains_independent_killing
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:20:36.94327+00:00
-- url     : https://prove2.me/submissions/3d9e5ec8-cd25-4220-b1eb-cc985da00cdf

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {D F : Type} [MeasurableSpace D] [MeasurableSpace F]
    (P : Measure D) (Q : Measure F) (E : Measure Mass)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure E]
    (X : Time → D → ℝ) (Z : Time × F → ℝ)
    (hX : ∀ t, Measurable (X t)) (hZ : Measurable Z)
    (hZero : ∀ᵐ c ∂E, c ≠ 0)
    (hPast : ∀ a : Time, IndepFun (fun w t => X (min t a) w)
      (fun w t => X (a+t) w - X a w) P)
    (hFuture : ∀ a : Time, P.map (fun w t => X (a+t) w - X a w) =
      Q.map (fun w t => Z (t,w)))
    (mk : Mass × (D × F) → Time → ℝ) (hmk : Measurable mk)
    (hFin : ∀ s : Time, 0 < s → ∀ᵐ p ∂P.prod Q,
      mk ((s : Mass),p) = fun t => if t < s then X t p.1 else X s p.1 + Z (t-s,p.2))
    (hInf : ∀ᵐ p ∂P.prod Q, mk (⊤,p) = fun t => X t p.1) :
    (E.prod (P.prod Q)).map (fun p => (p.1,mk p)) =
      E.prod (P.map (fun w t => X t w)) := by
  let full (w : D) (t : Time) := X t w
  have hfull : Measurable full := measurable_pi_lambda _ hX
  have hsection (c : Mass) (hc : c ≠ 0) :
      (P.prod Q).map (fun p => mk (c,p)) = P.map full := by
    by_cases htop : c = ⊤
    · rw [htop, Measure.map_congr hInf]
      exact (Measure.map_map hfull measurable_fst).symm.trans (by simp)
    let s := c.toNNReal
    have hcS : (s : Mass) = c := ENNReal.coe_toNNReal htop
    have hs : 0 < s := by
      by_contra! h
      exact hc (hcS.symm.trans (by simp [le_antisymm h zero_le]))
    let past (w : D) (t : Time) := X (min t s) w
    let fut (w : D) (t : Time) := X (s+t) w - X s w
    let new (w : F) (t : Time) := Z (t,w)
    let join (p : (Time → ℝ) × (Time → ℝ)) (t : Time) :=
      if t < s then p.1 t else p.1 s + p.2 (t-s)
    have hp : Measurable past := measurable_pi_lambda _ (fun t => hX _)
    have hf : Measurable fut := measurable_pi_lambda _ (fun t => (hX _).sub (hX _))
    have hn : Measurable new :=
      measurable_pi_lambda _ (fun t => hZ.comp (measurable_const.prodMk measurable_id))
    have hj : Measurable join := by
      apply measurable_pi_lambda
      intro t
      by_cases ht : t < s
      · simpa only [join,if_pos ht,Function.comp_def] using (measurable_pi_apply t).comp
          (measurable_fst : Measurable fun p : (Time → ℝ) × (Time → ℝ) => p.1)
      · simp only [join, if_neg ht]
        have h₁ : Measurable (fun p : (Time → ℝ) × (Time → ℝ) => p.1 s) :=
          (measurable_pi_apply s).comp measurable_fst
        have h₂ : Measurable (fun p : (Time → ℝ) × (Time → ℝ) => p.2 (t-s)) :=
          (measurable_pi_apply (t-s)).comp measurable_snd
        exact continuous_add.measurable.comp (h₁.prodMk h₂)
    have hJoinActual (w : D) : join (past w,fut w) = full w := by
      funext t
      by_cases ht : t < s
      · simp [join,past,full,ht,min_eq_left ht.le]
      · simp [join,past,fut,full,ht,add_tsub_cancel_of_le (le_of_not_gt ht)]
    have hJoinNew : ∀ᵐ p ∂P.prod Q, mk (c,p) = join (past p.1,new p.2) := by
      filter_upwards [hcS ▸ hFin s hs] with p h
      rw [h]
      funext t
      by_cases ht : t < s
      · simp [join,past,ht,min_eq_left ht.le]
      · simp [join,past,new,ht]
    rw [Measure.map_congr hJoinNew]
    change (P.prod Q).map (join ∘ Prod.map past new) = P.map full
    rw [← Measure.map_map hj (hp.prodMap hn), ← Measure.map_prod_map P Q hp hn]
    rw [← show P.map fut = Q.map new from hFuture s,
      ← (hPast s).map_prod_eq_prod_map_map hp.aemeasurable hf.aemeasurable,
      Measure.map_map hj (hp.prodMk hf)]
    exact Measure.map_congr (Eventually.of_forall hJoinActual)
  ext S hS
  have hPair : Measurable (fun p : Mass × (D × F) => (p.1,mk p)) :=
    measurable_fst.prodMk hmk
  rw [Measure.map_apply hPair hS, Measure.prod_apply (hPair hS), Measure.prod_apply hS]
  apply lintegral_congr_ae
  filter_upwards [hZero] with c hc
  change (P.prod Q) ((fun p => mk (c,p)) ⁻¹' ((Prod.mk c) ⁻¹' S)) =
    P.map full ((Prod.mk c) ⁻¹' S)
  have hm : Measurable (fun p : D × F => mk (c,p)) :=
    hmk.comp (measurable_const.prodMk measurable_id)
  have hSect : MeasurableSet ((Prod.mk c) ⁻¹' S) := measurable_prodMk_left hS
  calc
    _ = ((P.prod Q).map (fun p : D × F => mk (c,p))) ((Prod.mk c) ⁻¹' S) :=
      (Measure.map_apply hm hSect).symm
    _ = _ := congrArg (fun M : Measure (Time → ℝ) => M ((Prod.mk c) ⁻¹' S)) (hsection c hc)
