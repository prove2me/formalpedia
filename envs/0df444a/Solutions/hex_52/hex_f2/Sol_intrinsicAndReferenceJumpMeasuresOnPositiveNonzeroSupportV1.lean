-- Prove2me | solution 1 for intrinsicAndReferenceJumpMeasuresOnPositiveNonzeroSupportV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:02:38.97818+00:00
-- url     : https://prove2.me/submissions/d8ec12a3-01c6-4dfd-8d61-aadddf53511a

import Definitions.hex_d3.hex_0d.Def_Kyprianou_Ch04_PathJumpAndItoIntegral
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Kyprianou.Ch04 LevyStochCalc.Poisson
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} (X L : NNReal → Ω → ℝ) (w : Ω)
    (hx : Measurable (fun t => X t w)) (hl : Measurable (fun t => L t w))
    (ν : Measure ℝ) [SigmaFinite ν] (hν : ν {0} = 0) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    let S : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ ({0}ᶜ : Set ℝ)
    pathJumpMeasure X L w (B ∩ S) = pathJumpMeasure X L w B ∧
      referenceIntensity ν (B ∩ S) = referenceIntensity ν B := by
  let S : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ ({0}ᶜ : Set ℝ)
  have hS : MeasurableSet S := measurableSet_Ioi.prod (measurableSet_singleton 0).compl
  let Z (t : NNReal) := ((t : ℝ), X t w - L t w)
  let D : Set NNReal := {t | 0 < t ∧ X t w ≠ L t w}
  have hZ : Measurable Z := NNReal.continuous_coe.measurable.prodMk (hx.sub hl)
  have hsub : D ⊆ Z ⁻¹' S := by
    intro t ht
    exact ⟨by exact_mod_cast ht.1,by simpa [Z] using sub_ne_zero.mpr ht.2⟩
  change Measure.map Z (Measure.count.restrict D) (B ∩ S) =
    Measure.map Z (Measure.count.restrict D) B ∧
      referenceIntensity ν (B ∩ S) = referenceIntensity ν B
  constructor
  · rw [Measure.map_apply hZ (hB.inter hS), Measure.map_apply hZ hB,
      Measure.restrict_apply ((hB.inter hS).preimage hZ),Measure.restrict_apply (hB.preimage hZ)]
    have he : Z ⁻¹' (B ∩ S) ∩ D = Z ⁻¹' B ∩ D := by
      ext t
      constructor
      · rintro ⟨⟨hb,_⟩,hd⟩; exact ⟨hb,hd⟩
      · rintro ⟨hb,hd⟩; exact ⟨⟨hb,hsub hd⟩,hd⟩
    rw [he]
  · have hTime : (volume : Measure ℝ).restrict (Ici 0) (Ioi 0)ᶜ = 0 := by
      rw [Measure.restrict_apply measurableSet_Ioi.compl]
      have he : (Ioi (0 : ℝ))ᶜ ∩ Ici 0 = {0} := by ext t; simp [le_antisymm_iff,and_comm]
      rw [he]
      simp
    have hz : referenceIntensity ν Sᶜ = 0 := by
      have he : Sᶜ = ((Ioi (0 : ℝ))ᶜ ×ˢ univ) ∪ (univ ×ˢ ({0} : Set ℝ)) := by
        ext z
        simp only [S, Set.mem_compl_iff, Set.mem_prod, Set.mem_Ioi, Set.mem_union, Set.mem_univ, Set.mem_singleton_iff, true_and, and_true]
        tauto
      rw [he, referenceIntensity]
      apply measure_union_null
      · rw [Measure.prod_prod, hTime, zero_mul]
      · rw [Measure.prod_prod, hν, mul_zero]
    have hae : S =ᵐ[referenceIntensity ν] (univ : Set (ℝ × ℝ)) := by
      filter_upwards [show ∀ᵐ z ∂(referenceIntensity ν), z ∈ S from ae_iff.mpr hz] with z hz
      exact propext (iff_true_intro hz)
    exact measure_congr (Filter.EventuallyEq.inter (Filter.EventuallyEq.rfl : B =ᵐ[referenceIntensity ν] B) hae) |>.trans
      (by rw [inter_univ])

