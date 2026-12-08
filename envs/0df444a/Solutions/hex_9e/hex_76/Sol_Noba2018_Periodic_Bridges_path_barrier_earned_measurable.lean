-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.path_barrier_earned_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:57:42.802701+00:00
-- url     : https://prove2.me/submissions/c669c788-9b90-416e-a2b7-80912e0f2a74

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic
import Definitions.hex_cb.hex_35.Def_Noba2018_Periodic_PathRestart
import Theorems.hex_2d.hex_99.Thm_Kyprianou_Ch08_StageB_borelRightContinuousEvaluationFromDenseSamplesV1
open MeasureTheory Set Filter
open Noba2018.Periodic.PathRestart
open scoped NNReal ENNReal Topology _root_.Classical
set_option autoImplicit false
noncomputable section

theorem solution (q b : ℝ) (n : ℕ) :
    ∃ G : ℝ × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0)) → ℝ≥0∞, Measurable G ∧
      ∀ (x : ℝ) (X : ℝ≥0 → ℝ) (T : ℕ → ℝ≥0),
        (∀ t, ContinuousWithinAt X (Ici t) t) →
        (∀ t, ContinuousWithinAt (pathBarrierSurplus X T x b) (Ici t) t) →
        G (x,X,T) = pathBarrierEarned X T q x b n := by
  obtain ⟨d,hDens⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  obtain ⟨Eval,hmEval,hEval⟩ :=
    Kyprianou.Ch08.StageB.borelRightContinuousEvaluationFromDenseSamplesV1 d hDens
  let S := ℝ × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0))
  let C (z : S) (t : ℝ≥0) := Eval (t,fun k => z.2.1 (d k))
  let D (z : S) (j : ℕ) := z.2.2 j
  let B : Set S := {z | ∀ k, d k < D z n → 0 ≤ pathBarrierSurplus (C z) (D z) z.1 b (d k)}
  let J (z : S) := ENNReal.ofReal (Real.exp (-q*(D z n : ℝ))*pathBarrierPayment (C z) (D z) z.1 b n)
  let G := B.indicator J
  have hmC (t : S → ℝ≥0) (ht : Measurable t) : Measurable (fun z => C z (t z)) := by
    exact hmEval.comp (ht.prodMk (measurable_pi_lambda _ fun k =>
      (measurable_pi_apply (d k)).comp (measurable_fst.comp measurable_snd)))
  have hmD (i : ℕ) : Measurable (fun z => D z i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  have hmRec (i : ℕ) : Measurable (fun z => pathBarrierRecord (C z) (D z) z.1 b i) := by
    induction i with
    | zero => exact measurable_const
    | succ i ih =>
      exact ih.max ((measurable_fst.add (hmC _ (hmD i))).sub_const b)
  have hmPay (i : ℕ) : Measurable (fun z => pathBarrierPayment (C z) (D z) z.1 b i) :=
    (hmRec (i+1)).sub (hmRec i)
  have hmSur (t : ℝ≥0) : Measurable (fun z => pathBarrierSurplus (C z) (D z) z.1 b t) := by
    refine (measurable_fst.add (hmC _ measurable_const)).sub (Measurable.tsum fun i => ?_)
    exact Measurable.ite (measurableSet_le (hmD i) measurable_const) (hmPay i) measurable_const
  have hmB : MeasurableSet B := by
    have H₀ : B = ⋂ k : ℕ, {z : S | d k < D z n →
        0 ≤ pathBarrierSurplus (C z) (D z) z.1 b (d k)} := by ext z; simp [B]
    rw [H₀]
    refine MeasurableSet.iInter fun k : ℕ => ?_
    have H : {z : S | d k < D z n → 0 ≤ pathBarrierSurplus (C z) (D z) z.1 b (d k)} =
      {z | d k < D z n}ᶜ ∪ {z | 0 ≤ pathBarrierSurplus (C z) (D z) z.1 b (d k)} := by
      ext z; simp [imp_iff_not_or]
    rw [H]
    exact (measurableSet_lt measurable_const (hmD n)).compl.union
      (measurableSet_le measurable_const (hmSur (d k)))
  have hmJ : Measurable J :=
    (((measurable_const.mul (measurable_subtype_coe.comp (hmD n))).exp).mul (hmPay n)).ennreal_ofReal
  refine ⟨G,hmJ.indicator hmB,?_⟩
  intro x X T hX hR
  have hC : C (x,X,T) = X := funext (hEval X hX)
  have hD : D (x,X,T) = T := rfl
  have H : (x,X,T) ∈ B ↔ ∀ t < T n, 0 ≤ pathBarrierSurplus X T x b t := by
    change (∀ k, d k < D (x,X,T) n →
      0 ≤ pathBarrierSurplus (C (x,X,T)) (D (x,X,T)) x b (d k)) ↔ _
    rw [hC,hD]
    constructor
    · intro h t ht
      by_contra! hNeg
      have hh := (hR t).tendsto.eventually (Iio_mem_nhds hNeg)
      obtain ⟨u,hu,hU⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hh
      obtain ⟨z,hz,h₁,h₂⟩ := hDens.exists_between (lt_min hu ht)
      obtain ⟨k,rfl⟩ := hz
      have hn : pathBarrierSurplus X T x b (d k) < 0 :=
        hU ⟨h₁.le,h₂.trans_le (min_le_left _ _)⟩
      exact (not_lt_of_ge (h k (h₂.trans_le (min_le_right _ _)))) hn
    · intro h k hk
      exact h (d k) hk
  change B.indicator J (x,X,T) = _
  rw [Set.indicator]
  change (if (x,X,T) ∈ B then ENNReal.ofReal (Real.exp (-q*(D (x,X,T) n : ℝ))*
    pathBarrierPayment (C (x,X,T)) (D (x,X,T)) x b n) else 0) = _
  simp [H,hC,hD,pathBarrierEarned]
