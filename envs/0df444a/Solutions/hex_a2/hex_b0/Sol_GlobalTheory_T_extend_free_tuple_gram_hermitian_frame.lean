-- Prove2me | solution 1 for GlobalTheory.T.extend_free_tuple_gram_hermitian_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:49:37.014034+00:00
-- url     : https://prove2.me/submissions/b860fe1d-14c5-4126-8b52-466b46daed81

import Mathlib
import Definitions.hex_b3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtendFreeTupleGramHermitianFrame
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_26.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtendFreeTupleGramHermitianFrameStatement
import Theorems.hex_9c.hex_27.Thm_GlobalTheory_FrameExtend_extend_frame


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (v : HeightOneSpectrum (𝓞 F)), ∀ (r : ℕ) (P : Frame E n r) (T : F), P.IsStd σ J T → ∀ y : Fin (r + 1) → Fin n → Fv F v ⊗[F] E, LinearIndependent (Fv F v ⊗[F] E) y → gramR (Fv F v) σ J y = (gramE σ J (F0 P)).map (inclR (Fv F v)) → ∃ f : Fin r → Fin n → Fv F v ⊗[F] E, gramR (Fv F v) σ J (Fin.append y f) = (gramE σ J (tupH P)).map (inclR (Fv F v)) := by
  first | exact @GlobalTheory.FrameExtend.extend_frame | exact GlobalTheory.FrameExtend.extend_frame | (intros; apply GlobalTheory.FrameExtend.extend_frame <;> assumption)
end _root_.GlobalTheory.T
