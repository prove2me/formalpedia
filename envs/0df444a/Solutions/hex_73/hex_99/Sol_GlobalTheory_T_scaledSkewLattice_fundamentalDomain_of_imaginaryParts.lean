-- Prove2me | solution 1 for GlobalTheory.T.scaledSkewLattice_fundamentalDomain_of_imaginaryParts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:16:36.040796+00:00
-- url     : https://prove2.me/submissions/ec404b5b-286a-4688-9c59-4dc7b312ad8e

import Mathlib
import Definitions.hex_9d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ScaledSkewLatticeFundamentalDomainOfImaginaryPar
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
import Definitions.hex_b7.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ScaledSkewLatticeFundamentalDomainOfImaginaryParStatement
import Theorems.hex_eb.hex_29.Thm_GlobalTheory_SnMass_SkewDom_skewDom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.SkewVol
open scoped TensorProduct ENNReal nonZeroDivisors Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (I : FractionalIdeal (𝓞 E)⁰ E), (∀ x ∈ I, σ x ∈ I) → ∀ (θ : 𝓞 E), (θ : E) + σ θ = 1 → ∀ (c : ℝ), 0 < c → ∀ (D : Set (InfinitePlace E → ℝ)) (m : ℝ≥0∞), MeasurableSet D → (∀ y, ∃! l, l ∈ {b | ∃ x ∈ I, imV x = b} ∧ y + l ∈ D) → volume D = m → HasDom volume (skewLat (σ : E →+* E) I c : Set (InfinitePlace E → ℝ)) (ENNReal.ofReal ((2 * c) ^ Fintype.card (InfinitePlace E)) * m) := by
  first | exact @GlobalTheory.SnMass.SkewDom.skewDom | exact GlobalTheory.SnMass.SkewDom.skewDom | (intros; apply GlobalTheory.SnMass.SkewDom.skewDom <;> assumption)
end _root_.GlobalTheory.T
