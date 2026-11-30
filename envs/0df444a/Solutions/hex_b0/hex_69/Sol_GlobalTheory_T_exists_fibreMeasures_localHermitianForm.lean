-- Prove2me | solution 1 for GlobalTheory.T.exists_fibreMeasures_localHermitianForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:45:09.706588+00:00
-- url     : https://prove2.me/submissions/6f703fe4-a5cd-4e63-a56a-a9633a703ff6

import Mathlib
import Definitions.hex_10.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFibreMeasuresLocalHermitianForm
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_16.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFibreMeasuresLocalHermitianFormStatement
import Theorems.hex_a8.hex_46.Thm_GlobalTheory_HermFibreLocal_exists_isFibreFamily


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → 1 ≤ M → ∀ (v : HeightOneSpectrum (𝓞 F)) (μ : Measure (Fin 1 → Fin M → Fv F v ⊗[F] E)) (ν : Measure (Fv F v)), μ.IsAddHaarMeasure → ν.IsAddHaarMeasure → ∃ fib : Fv F v → Measure (Fin 1 → Fin M → Fv F v ⊗[F] E), IsFibreFamily μ (fun X => qR (Fv F v) σ J (X 0)) id Set.univ ν {c | c ≠ 0} fib := by
  first | exact @GlobalTheory.HermFibreLocal.exists_isFibreFamily | exact GlobalTheory.HermFibreLocal.exists_isFibreFamily | (intros; apply GlobalTheory.HermFibreLocal.exists_isFibreFamily <;> assumption)
end _root_.GlobalTheory.T
