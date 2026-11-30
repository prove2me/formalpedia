-- Prove2me | solution 1 for GlobalTheory.SnMass.Push.lintegral_comp_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:27:12.453158+00:00
-- url     : https://prove2.me/submissions/a7283407-87db-4a44-b2fb-3cc24914e242

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_a9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralFintypeProd
import Theorems.hex_7e.hex_ef.Thm_GlobalTheory_SnMass_Push_lintegral_fintype_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass
open scoped TensorProduct ENNReal nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.Push
namespace GlobalTheory.SnMass.Push
theorem _root_.solution {ι : Type} [Fintype ι] {X : ι → Type} {mX : ∀ i, MeasurableSpace (X i)}
    {μ : (i : ι) → Measure (X i)} [∀ i, SigmaFinite (μ i)] {G : Type} [MeasurableSpace G] (α : Measure G)
    (ρ : G → ∀ i, X i) (hρ : Measurable ρ)
    (h : ∀ B : ∀ i, Set (X i), (∀ i, MeasurableSet (B i)) → α (ρ ⁻¹' Set.pi Set.univ B) = ∏ i, μ i (B i))
    (f : (i : ι) → X i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun g => ∏ i, f i (ρ g i)) ∧ ∫⁻ g, ∏ i, f i (ρ g i) ∂α = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  have hm : Measurable fun x : ∀ i, X i => ∏ i, f i (x i) :=
    Finset.measurable_prod _ fun i _ => (hf _).comp (measurable_pi_apply i)
  have he : Measure.pi μ = α.map ρ := Measure.pi_eq fun B hB => by
    rw [Measure.map_apply hρ (MeasurableSet.univ_pi hB), h B hB]
  refine ⟨hm.comp hρ, ?_⟩
  rw [← lintegral_fintype_prod f hf, he, lintegral_map hm hρ]
end GlobalTheory.SnMass.Push
