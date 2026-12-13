-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvBandOccupationShifted
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:57:02.391582+00:00
-- url     : https://prove2.me/submissions/f30ac5e4-87c1-4884-bc8c-d3228b9a347e

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
import Theorems.hex_e7.hex_48.Thm_RefractedLevy2010_Bridges_bvRefractionAboveThreshold
import Theorems.hex_a0.hex_9d.Thm_RefractedLevy2010_Bridges_passageComparisonUntilLower
import Theorems.hex_3f.hex_5a.Thm_RefractedLevy2010_Bridges_classicalBandDensity

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 600000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b q a x : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 ≤ q)
    (hba : b < a) (hbx : b ≤ x) (hxa : x ≤ a)
    (V : ℝ → ℝ) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (B : Set ℝ) (hB : MeasurableSet B) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    occupation P U q (fun ω => min (lower U b ω) (upper U a ω)) B =
      ∫⁻ y in B, ENNReal.ofReal (baseDensity V (a-b) (x-b) (y-b)) := by
  obtain ⟨Y,hY,_,_,hψ,hd⟩ := Bridges.subtractDeterministicDrift X δ
  let Z (t : ℝ≥0) (ω : Ω) := x+X.X t ω-δ*(t : ℝ)
  let Y' := baseProcess Y (x-b)
  let C := (fun y : ℝ => b+y) ⁻¹' B
  have hC : MeasurableSet C := hB.preimage (measurable_const.add measurable_id)
  have hYZ (t : ℝ≥0) (ω : Ω) : Z t ω = b+Y' t ω := by
    dsimp [Y',baseProcess,Z]
    rw [hY t ω]
    ring
  have hUp (ω : Ω) : upper Y' (a-b) ω = upper Z a ω := by
    have h (t : ℝ≥0) : a-b < Y' t ω ↔ a < Z t ω := by rw [hYZ]; constructor <;> intro H <;> linarith
    simp only [upper,h]
  have hLo (ω : Ω) : lower Y' 0 ω = lower Z b ω := by
    have h (t : ℝ≥0) : Y' t ω < 0 ↔ Z t ω < b := by rw [hYZ]; constructor <;> intro H <;> linarith
    simp only [lower,h]
  have hcut : occupation P U q (fun ω => min (lower U b ω) (upper U a ω)) B =
      occupation P Y' q (fun ω => min (lower Y' 0 ω) (upper Y' (a-b) ω)) C := by
    unfold occupation
    apply lintegral_congr_ae
    filter_upwards [Bridges.bvRefractionAboveThreshold X δ b x hδ hBV U hU] with ω hω
    have hPass := Bridges.passageComparisonUntilLower U Z ω a b hω.2.1 hω.2.2
    have hc : min (lower U b ω) (upper U a ω) = min (lower Y' 0 ω) (upper Y' (a-b) ω) := by
      rw [hLo,hUp,← hPass.1]
      by_cases hu : upper U a ω < lower U b ω
      · rw [hPass.2.2 hu]
      · have hz : lower U b ω ≤ upper Z a ω := by
          rw [hPass.1]; exact le_of_not_gt (fun H => hu (hPass.2.1.mpr H))
        rw [min_eq_left (le_of_not_gt hu),min_eq_left hz]
    apply lintegral_congr
    intro t
    by_cases ht : ENNReal.ofReal t < min (lower U b ω) (upper U a ω)
    · have hT : (t.toNNReal : ℝ≥0∞) ≤ lower U b ω :=
        (ht.trans_le (min_le_left _ _)).le
      have hZ := (hω.2.2 t.toNNReal hT).trans (hYZ t.toNNReal ω)
      have he : ENNReal.ofReal t < min (lower Y' 0 ω) (upper Y' (a-b) ω) := hc ▸ ht
      by_cases hi : Y' t.toNNReal ω ∈ C
      · change b+Y' t.toNNReal ω ∈ B at hi
        have hui : U t.toNNReal ω ∈ B := hZ.symm ▸ hi
        exact (if_pos ⟨hui,ht⟩).trans (if_pos ⟨hi,he⟩).symm
      · have hui : U t.toNNReal ω ∉ B := fun H => hi (show b+Y' t.toNNReal ω ∈ B from hZ ▸ H)
        exact (if_neg (fun H => hui H.1)).trans (if_neg (fun H => hi H.1)).symm
    · have he : ¬ ENNReal.ofReal t < min (lower Y' 0 ω) (upper Y' (a-b) ω) := fun H => ht (hc.symm ▸ H)
      exact (if_neg (fun H => ht H.2)).trans (if_neg (fun H => he H.2)).symm
  have hVY : IsScaleFunction Y q V := by
    refine ⟨hV.1,hV.2.1,hV.2.2.1,hV.2.2.2.1,?_⟩
    intro θ hθ H
    simpa only [hψ,neg_mul] using hV.2.2.2.2 θ hθ (by simpa only [hψ] using H)
  have hYnon : ¬ (Y.BoundedVariation ∧ Y.drift ≤ 0) := fun H => by
    rw [hd] at H
    exact (sub_pos.mpr (hδ.2 hBV)).not_ge H.2
  have hInner := Bridges.classicalBandDensity Y hYnon q hq V hVY (a-b) (sub_pos.mpr hba)
    (x-b) ⟨sub_nonneg.mpr hbx,sub_le_sub_right hxa b⟩
  rw [hcut,hInner.2.2 C hC]
  let G (y : ℝ) := ENNReal.ofReal (baseDensity V (a-b) (x-b) (y-b))
  have hpres : MeasurePreserving (fun y : ℝ => b+y) volume volume := measurePreserving_add_left volume b
  have hmeas : MeasurableEmbedding (fun y : ℝ => b+y) := (Homeomorph.addLeft b).measurableEmbedding
  refine (lintegral_congr fun y => ?_).trans (hpres.setLIntegral_comp_preimage_emb hmeas G B)
  dsimp [G]
  rw [add_sub_cancel_left]
