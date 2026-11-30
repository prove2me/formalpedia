-- Prove2me | solution 1 for GlobalTheory.ConjStabiliserHaar.gramR_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:26:16.033128+00:00
-- url     : https://prove2.me/submissions/61a55a85-3c09-4fdb-8651-32b718788c65

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_a3.hex_51.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalUnitaryGroupStabilizersUnimodularFinitePlac
import Definitions.hex_f9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalUnitaryGroupTuplesTopologicalFacts
import Definitions.hex_7f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardFrameGramDetNeZero
import Definitions.hex_de.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFlagDualBasis
import Definitions.hex_67.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHaarFrameStabiliserCompatibleFibreStatement
import Definitions.hex_45.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramMapFibreMeasureUnitriangularInvariantStatement
import Definitions.hex_84.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SimilitudeConjPreservesUnitaryHaarAtFinitePlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.ConjStabiliserHaar
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {n a : ℕ} (J : Matrix (Fin n) (Fin n) E)
namespace GlobalTheory.ConjStabiliserHaar
theorem _root_.solution [TopologicalSpace R] (g : HA R σ J) (X : Fin a → Fin n → R ⊗[F] E) :
    gramR R σ J (g • X) = gramR R σ J X := by
  ext i j
  exact hR_lin g (X i) (X j)
end GlobalTheory.ConjStabiliserHaar
