-- Prove2me | solution 1 for GlobalTheory.GaussMean.OneVec.density_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:24:50.432025+00:00
-- url     : https://prove2.me/submissions/8864a9b8-c5fb-4714-90b5-38d3078593b6

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.OneVec
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
variable {X Y : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [MeasurableSpace Y] [BorelSpace Y]
omit [IsTopologicalAddGroup X] [IsTopologicalAddGroup Y]
namespace GlobalTheory.GaussMean.OneVec
theorem _root_.solution {V Z : Type} [MeasurableSpace V] (e : X ≃ₜ+ Y) {μ : Measure V} {ν : Measure X}
    {f : V → Z} {ι : Y → Z} (hι : Function.Injective ι) {f' : V → X} (hf : ∀ v, f v = ι (e (f' v)))
    {B' : Set Y} {B : Set X} (hB : ∀ s ∈ B, e s ∈ B') {Φ : V → ℂ} {g : Y → ℂ}
    (h : IsContDensityOn μ f ι (ν.map e) B' Φ g) : IsContDensityOn μ f' id ν B Φ (fun s => g (e s)) := by
  obtain ⟨hg, hS⟩ := h
  set m : X ≃ᵐ Y := e.toHomeomorph.toMeasurableEquiv with hm
  refine ⟨hg.comp e.continuous.continuousOn (fun s hs => hB s hs), fun S hSc hSB => ?_⟩
  have h1 := hS (e '' S) (hSc.image e.continuous) (by rintro _ ⟨s, hs, rfl⟩; exact hB s (hSB hs))
  have hpre : f ⁻¹' (ι '' (e '' S)) = f' ⁻¹' (id '' S) := by
    ext v
    constructor
    · rintro ⟨y, ⟨s, hs, rfl⟩, hy⟩
      rw [hf v] at hy
      have hs' : s = f' v := EquivLike.injective e (hι hy)
      exact ⟨f' v, hs' ▸ hs, rfl⟩
    · rintro ⟨s, hs, hsv⟩
      exact ⟨e s, ⟨s, hs, rfl⟩, by rw [hf v, ← hsv]; rfl⟩
  rw [hpre] at h1
  rw [h1]
  have hmap : ν.map e = ν.map m := rfl
  rw [hmap, setIntegral_map_equiv]
  rw [show ⇑m ⁻¹' (⇑e '' S) = S from Set.preimage_image_eq S (EquivLike.injective e)]
  rfl
end GlobalTheory.GaussMean.OneVec
