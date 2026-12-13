-- Prove2me | solution 1 for RefractedLevy2010.Bridges.occupationSingletonFatou
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:34:02.590485+00:00
-- url     : https://prove2.me/submissions/9d861ab4-b237-48d6-9270-e3b0979b4a5c

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℝ≥0 → Ω → ℝ) (hU : Regular U)
    (Un : ℕ → ℝ≥0 → Ω → ℝ) (hUn : ∀ n, Regular (Un n))
    (hlim : UniformOnCompacts P Un U)
    (q a l u : ℝ) (hl : l < a) (hu : a < u) :
    occupation P U q (fun _ => ⊤) {a} ≤
      liminf (fun n => occupation P (Un n) q (fun _ => ⊤) (Icc l u)) atTop := by
  classical
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let f (V : ℝ≥0 → Ω → ℝ) (B : Set ℝ) (z : Ω × ℝ) : ℝ≥0∞ :=
    if V z.2.toNNReal z.1 ∈ B then ENNReal.ofReal (Real.exp (-q*z.2)) else 0
  have hfm (V : ℝ≥0 → Ω → ℝ) (hV : Regular V) (B : Set ℝ) (hB : MeasurableSet B) :
      Measurable (f V B) :=
    ((measurable_const.mul measurable_snd).exp.ennreal_ofReal).ite
      (hB.preimage (hV.1.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)))
      measurable_const
  have hEq (V : ℝ≥0 → Ω → ℝ) (hV : Regular V) (B : Set ℝ) (hB : MeasurableSet B) :
      occupation P V q (fun _ => ⊤) B = ∫⁻ z, f V B z ∂P.prod μ := by
    rw [MeasureTheory.lintegral_prod _ (hfm V hV B hB).aemeasurable]
    simp only [occupation, f, ENNReal.ofReal_lt_top, and_true, μ]
  simp_rw [hEq U hU {a} (measurableSet_singleton a),
    show ∀ n, occupation P (Un n) q (fun _ => ⊤) (Icc l u) =
      ∫⁻ z, f (Un n) (Icc l u) z ∂P.prod μ from fun n => hEq (Un n) (hUn n) _ measurableSet_Icc]
  refine (lintegral_mono_ae ?_).trans
    (lintegral_liminf_le fun n => hfm (Un n) (hUn n) _ measurableSet_Icc)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le (hfm _ hU _ (measurableSet_singleton a))
    (Measurable.liminf fun n => hfm _ (hUn n) _ measurableSet_Icc))).mpr
  have H : ∀ᵐ w ∂P, ∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ N : ℕ,
      ∀ n ≥ N, ∀ t ≤ (k : ℝ≥0), |Un n t w - U t w| < ε :=
    ae_all_iff.mpr fun k => hlim (k : ℝ≥0)
  filter_upwards [H] with w hw
  refine Eventually.of_forall fun t => ?_
  apply le_liminf_of_le (by isBoundedDefault)
  by_cases ht : U t.toNNReal w = a
  · let ε : ℝ := min (a-l) (u-a)
    have hε : 0 < ε := lt_min (sub_pos.mpr hl) (sub_pos.mpr hu)
    obtain ⟨k,hk⟩ := exists_nat_ge t.toNNReal
    obtain ⟨N,hN⟩ := hw k ε hε
    refine eventually_atTop.mpr ⟨N,fun n hn => ?_⟩
    have h := (abs_lt.mp (hN n hn t.toNNReal hk))
    rw [ht] at h
    have ht' : Un n t.toNNReal w ∈ Icc l u := by
      have h1 : ε ≤ a-l := min_le_left _ _
      have h2 : ε ≤ u-a := min_le_right _ _
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    simp [f, ht, ht']
  · exact Eventually.of_forall fun n => by simp [f, ht]
