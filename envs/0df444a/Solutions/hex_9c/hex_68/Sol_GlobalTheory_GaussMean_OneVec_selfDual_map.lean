-- Prove2me | solution 1 for GlobalTheory.GaussMean.OneVec.selfDual_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:53:49.377049+00:00
-- url     : https://prove2.me/submissions/e526344d-34ca-48ca-875e-e2cde678f0ac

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
namespace GlobalTheory.GaussMean.OneVec
theorem _root_.solution (e : X ≃ₜ+ Y) {ν : Measure X} {χ : X → X → ℂ} {χ' : Y → Y → ℂ}
    (hχ : ∀ s t, χ' (e s) (e t) = χ s t) (h : SelfDual ν χ) : SelfDual (ν.map e) χ' := by
  obtain ⟨hH, hF⟩ := h
  set m : X ≃ᵐ Y := e.toHomeomorph.toMeasurableEquiv with hm
  have hmap : ν.map e = ν.map m := rfl
  refine ⟨?_, ?_⟩
  · exact ContinuousAddEquiv.isAddHaarMeasure_map ν e
  intro Φ hc hs hI z
  rw [hmap] at hI ⊢
  have hinner : ∀ t : X, ∫ x, Φ x * χ' x (e t) ∂(ν.map m) = ∫ s, Φ (e s) * χ s t ∂ν := by
    intro t
    rw [integral_map_equiv]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    show Φ (e s) * χ' (e s) (e t) = Φ (e s) * χ s t
    rw [hχ]
  have hIΨ : Integrable (fun t => ∫ s, Φ (e s) * χ s t ∂ν) ν := by
    have h0 := (integrable_map_equiv m _).mp hI
    exact h0.congr (ae_of_all _ fun t => hinner t)
  have key := hF (fun s => Φ (e s)) (hc.comp e.continuous) (hs.comp_homeomorph e.toHomeomorph) hIΨ (e.symm z)
  rw [integral_map_equiv]
  calc ∫ t, (∫ x, Φ x * χ' x (m t) ∂(ν.map m)) * χ' (m t) z ∂ν
      = ∫ t, (∫ s, Φ (e s) * χ s t ∂ν) * χ t (e.symm z) ∂ν := by
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        show (∫ x, Φ x * χ' x (e t) ∂(ν.map m)) * χ' (e t) z =
          (∫ s, Φ (e s) * χ s t ∂ν) * χ t (e.symm z)
        rw [hinner t, ← hχ t (e.symm z), e.apply_symm_apply]
    _ = Φ (-z) := by rw [key, map_neg, e.apply_symm_apply]
end GlobalTheory.GaussMean.OneVec
