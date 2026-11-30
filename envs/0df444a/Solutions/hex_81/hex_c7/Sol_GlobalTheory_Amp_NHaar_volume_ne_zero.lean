-- Prove2me | solution 1 for GlobalTheory.Amp.NHaar.volume_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:38:32.334057+00:00
-- url     : https://prove2.me/submissions/99db0c6f-2ed3-46f2-990c-16bf96e19481

import Mathlib
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorphStatement
import Definitions.hex_02.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NHaar
namespace GlobalTheory.Amp.NHaar
theorem _root_.solution (k r : ℕ) : (volume : Measure ((UT r → ℂ) × PPar k r)) ≠ 0 := by
  rw [← Measure.measure_univ_ne_zero, Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod,
    Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod,
    Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod]
  have h1 : (volume : Measure (Fin (k + 1) → ℂ)).IsOpenPosMeasure := inferInstance
  have : (volume : Measure (Fin r → Fin (k + 1) → ℂ)).IsOpenPosMeasure :=
    Measure.pi.isOpenPosMeasure (μ := fun _ : Fin r => (volume : Measure (Fin (k + 1) → ℂ)))
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ ?_)) <;>
    exact (isOpen_univ.measure_pos _ Set.univ_nonempty).ne'
end GlobalTheory.Amp.NHaar
