-- Prove2me | solution 1 for GlobalTheory.T.exists_cmExtension_mixedSpace_realCoords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:54:08.706153+00:00
-- url     : https://prove2.me/submissions/6b1c20ba-b9ed-4628-ba4a-ec029dd61c58

import Mathlib
import Definitions.hex_aa.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCmExtensionMixedSpaceRealCoords
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
import Definitions.hex_d8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCmExtensionMixedSpaceRealCoordsStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_99.Thm_GlobalTheory_SnMass_ReCoords_mixedSpace_reCoords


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∃ e : mixedEmbedding.mixedSpace F ≃L[ℝ] (InfinitePlace E → ℝ), MeasurePreserving e volume volume ∧ ∀ y : F, e (mixedEmbedding F y) = reV (algebraMap F E y) := by
  first | exact @GlobalTheory.SnMass.ReCoords.mixedSpace_reCoords | exact GlobalTheory.SnMass.ReCoords.mixedSpace_reCoords | (intros; apply GlobalTheory.SnMass.ReCoords.mixedSpace_reCoords <;> assumption)
end _root_.GlobalTheory.T
