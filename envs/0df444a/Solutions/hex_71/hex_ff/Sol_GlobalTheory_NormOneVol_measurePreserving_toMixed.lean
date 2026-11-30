-- Prove2me | solution 1 for GlobalTheory.NormOneVol.measurePreserving_toMixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:03:58.614357+00:00
-- url     : https://prove2.me/submissions/24231ea4-3d6d-4590-a5a5-f045e4e750b4

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_68.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlNormOneAdelicQuotientVolumeOneEqResidue
import Theorems.hex_0c.hex_32.Thm_GlobalTheory_NormOneVol_isEmpty_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.NormOneVol
variable (E : Type) [Field E] [NumberField E]
open NumberField.mixedEmbedding NumberField.InfinitePlace
variable {E}
open scoped Classical
namespace GlobalTheory.NormOneVol
theorem _root_.solution (hE : IsTotallyComplex E) : MeasurePreserving (toMixed E) volume volume := by
  have := isEmpty_real hE
  have h1 : MeasurePreserving (fun (x : InfinitePlace E → Fin 1 → Fin 1 → ℂ) (w : InfinitePlace E) => x w 0 0)
      volume volume :=
    volume_preserving_pi fun w =>
      (volume_preserving_funUnique (Fin 1) ℂ).comp (volume_preserving_funUnique (Fin 1) (Fin 1 → ℂ))
  have h2 := (volume_measurePreserving_piCongrLeft (fun _ : InfinitePlace E => ℂ)
    (Equiv.subtypeUnivEquiv (p := IsComplex) hE.isComplex)).symm
  have h3 : MeasurePreserving (fun z : {w : InfinitePlace E // IsComplex w} → ℂ => ((0, z) : mixedSpace E))
      volume volume := by
    refine ⟨measurable_prodMk_left, ?_⟩
    rw [Measure.volume_eq_prod, volume_pi (α := fun _ : {w : InfinitePlace E // IsReal w} => ℝ),
      Measure.pi_of_empty _ 0, Measure.dirac_prod]
  exact h3.comp (h2.comp h1)
end GlobalTheory.NormOneVol
