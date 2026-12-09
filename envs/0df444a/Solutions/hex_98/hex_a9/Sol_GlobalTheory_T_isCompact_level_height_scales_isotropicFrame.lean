-- Prove2me | solution 1 for GlobalTheory.T.isCompact_level_height_scales_isotropicFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T00:01:28.619598+00:00
-- url     : https://prove2.me/submissions/5e24faef-447c-4b61-b69f-91bc1347568f

import Mathlib
import Definitions.hex_20.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactLevelHeightScalesIsotropicFrame
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_a1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactLevelHeightScalesIsotropicFrameStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_b3.hex_42.Thm_GlobalTheory_ResidueEisenstein_HtCont_isCompact_isHt_scales


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E) (L : Submodule (𝓞 E) (Fin n → E)) (a : GL (Fin n) (AF F ⊗[F] E)) (h : GAd σ J → ℝ), DataJ σ J X Y L a h → IsCompact (levelAll σ J L a : Set (GAd σ J)) ∧ IsHt (levelAll σ J L a) h ∧ ∀ p β, ScalesBy σ J X p β → ∀ g, h (p * g) = absE F E (Matrix.GeneralLinearGroup.det β) * h g := by
  first | exact @GlobalTheory.ResidueEisenstein.HtCont.isCompact_isHt_scales | exact GlobalTheory.ResidueEisenstein.HtCont.isCompact_isHt_scales | (intros; apply GlobalTheory.ResidueEisenstein.HtCont.isCompact_isHt_scales <;> assumption)
end _root_.GlobalTheory.T
