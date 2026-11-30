-- Prove2me | solution 1 for GlobalTheory.T.siegel_one_vector_measurable_of_compactSupport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:51:56.933711+00:00
-- url     : https://prove2.me/submissions/1ee976ed-223d-4cdf-b667-6995ba73ca06

import Mathlib
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelOneVectorMeasurableOfCompactSupport
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_38.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelOneVectorMeasurableOfCompactSupportStatement
import Theorems.hex_6f.hex_b8.Thm_GlobalTheory_OneVecMeas_sw1b2_of_cc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open scoped TensorProduct ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.GaussMean.OneVectorCc → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → SW1b2 F E σ M J := by
  first | exact @GlobalTheory.OneVecMeas.sw1b2_of_cc | exact GlobalTheory.OneVecMeas.sw1b2_of_cc | (intros; apply GlobalTheory.OneVecMeas.sw1b2_of_cc <;> assumption)
end _root_.GlobalTheory.T
