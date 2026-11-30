-- Prove2me | solution 1 for GlobalTheory.T.exists_haarMeasure_unipotentRadical_covolume_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:46:28.543958+00:00
-- url     : https://prove2.me/submissions/813e1e63-baa1-49cb-b065-017d993312ea

import Mathlib
import Definitions.hex_61.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHaarMeasureUnipotentRadicalCovolumeOne
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_75.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHaarMeasureUnipotentRadicalCovolumeOneStatement
import Theorems.hex_29.hex_fc.Thm_GlobalTheory_NsubHaarCovol_exists_haar_covol_one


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (P : Frame E n r) (T : F), P.IsStd σ J T → ∃ μ : Measure (Nsub (AF F) σ J P), μ.IsHaarMeasure ∧ covol μ = 1 := by
  first | exact @GlobalTheory.NsubHaarCovol.exists_haar_covol_one | exact GlobalTheory.NsubHaarCovol.exists_haar_covol_one | (intros; apply GlobalTheory.NsubHaarCovol.exists_haar_covol_one <;> assumption)
end _root_.GlobalTheory.T
