-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvBandOccupationBelow
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:06:15.682909+00:00
-- url     : https://prove2.me/submissions/b17f0123-b2e6-44c6-b401-73a205ce8d70

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_f8.hex_37.Thm_RefractedLevy2010_Bridges_belowThresholdBandGeometry
import Theorems.hex_e8.hex_a7.Thm_RefractedLevy2010_Bridges_classicalUpperExitExact
import Theorems.hex_3f.hex_5a.Thm_RefractedLevy2010_Bridges_classicalBandDensity
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 650000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (δ b q a x : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 < q)
    (hb : 0 < b) (hba : b < a) (hx : 0 ≤ x) (hxb : x ≤ b)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (B : Set ℝ) (hB : MeasurableSet B) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (p : ℝ → ℝ)
    (hp : occupation P U q (fun ω => min (lower U 0 ω) (upper U a ω)) B = ENNReal.ofReal (p x))
    (hRestart : ∀ (T : Ω → ℝ≥0∞), IsStoppingTime 𝓕 T →
        let K := fun ω => min (lower U 0 ω) (upper U a ω)
        let A := {ω | T ω < K ω}
        occupation P U q K B = occupation P U q (fun ω => min (T ω) (K ω)) B +
          ENNReal.ofReal (∫ ω in A, Real.exp (-q*(T ω).toReal)*p (U (T ω).toNNReal ω) ∂P)) :
    ENNReal.ofReal (p x) =
      (∫⁻ y in B, ENNReal.ofReal (baseDensity W b x y)) +
        ENNReal.ofReal ((W x/W b)*p b) := by
  let T := upper U b
  let K := fun ω => min (lower U 0 ω) (upper U a ω)
  let Y := baseProcess X x
  let L' := lower Y 0
  let T' := upper Y b
  let A := {ω | T ω < K ω}
  have hg := Bridges.belowThresholdBandGeometry X δ b x a hδ.1.le hx hxb hb hba U hU
  have hNo : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun h => (hδ.1.trans (hδ.2 hBV)).not_ge h.2
  have hTs : IsStoppingTime 𝓕 T := (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 b).1
  have hKs : IsStoppingTime 𝓕 K := ((Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 0).2).min
    ((Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 a).1)
  have hA : MeasurableSet[hTs.measurableSpace] A := by
    have he : A = ({ω | T ω ≤ K ω} : Set Ω) \ {ω | T ω = K ω} := by
      ext ω; change T ω < K ω ↔ T ω ≤ K ω ∧ T ω ≠ K ω; exact lt_iff_le_and_ne
    rw [he]
    exact (hTs.measurableSet_le_stopping_time hKs).diff (hTs.measurableSet_eq_stopping_time hKs)
  have hAm : MeasurableSet A := hTs.measurableSpace_le _ hA
  have hf : occupation P U q (fun ω => min (T ω) (K ω)) B =
      occupation P Y q (fun ω => min (L' ω) (T' ω)) B := by
    unfold occupation
    apply lintegral_congr_ae
    filter_upwards [hg] with ω ⟨h1,h2,h3,h4,h5⟩
    change min (T ω) (K ω) = min (L' ω) (T' ω) at h4
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with t ht
    by_cases htime : ENNReal.ofReal t < min (L' ω) (T' ω)
    · have htT : (t.toNNReal : ℝ≥0∞) ≤ T ω :=
        (htime.trans_le (min_le_right _ _)).le.trans h1.symm.le
      have htime' : ENNReal.ofReal t < min (T ω) (K ω) := h4.symm ▸ htime
      have hE : U t.toNNReal ω = Y t.toNNReal ω := h5 t.toNNReal htT
      by_cases hb : Y t.toNNReal ω ∈ B
      · have hu : U t.toNNReal ω ∈ B := hE.symm ▸ hb
        exact (if_pos ⟨hu,htime'⟩).trans (if_pos ⟨hb,htime⟩).symm
      · have hu : ¬ U t.toNNReal ω ∈ B := fun H => hb (hE ▸ H)
        exact (if_neg (fun H => hu H.1)).trans (if_neg (fun H => hb H.1)).symm
    · have htime' : ¬ ENNReal.ofReal t < min (T ω) (K ω) := fun H => htime (h4 ▸ H)
      exact (if_neg (fun H => htime' H.2)).trans (if_neg (fun H => htime H.2)).symm
  have hd := Bridges.classicalBandDensity X hNo q hq.le W hW b hb x ⟨hx,hxb⟩
  have hd' := hd.2.2 B hB
  have hdisc : (∫ ω in A, Real.exp (-q*(T ω).toReal)*p (U (T ω).toNNReal ω) ∂P) =
      (W x/W b)*p b := by
    have he : (∫ ω in A, Real.exp (-q*(T ω).toReal)*p (U (T ω).toNNReal ω) ∂P) =
        ∫ ω in A, Real.exp (-q*(T ω).toReal)*p b ∂P := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hAm (μ := P),ae_mono Measure.restrict_le_self hg] with ω hw
        ⟨h1,h2,h3,h4,h5⟩
      exact congrArg (fun s => Real.exp (-q*(T ω).toReal)*p s) (h3 hw)
    rw [he,integral_mul_const]
    congr 1
    have hu := Bridges.classicalUpperExitExact X hNo q hq.le W hW b hb x hxb
    rw [← hu,← integral_indicator hAm,exitValue]
    apply integral_congr_ae
    filter_upwards [hg] with ω ⟨h1,h2,h3,h4,h5⟩
    by_cases hw : ω ∈ A
    · have hs : upper Y b ω < lower Y 0 ω := h2.mp hw
      rw [indicator_of_mem hw]
      split_ifs with H
      · exact congrArg (fun t : ℝ≥0∞ => Real.exp (-q*t.toReal)) h1
      · exact False.elim (H ⟨hs,hs.trans_le le_top⟩)
    · rw [indicator_of_notMem hw]
      split_ifs with H
      · exact False.elim (hw (h2.mpr H.1))
      · rfl
  rw [← hp,hRestart T hTs,hf,hd',hdisc]
