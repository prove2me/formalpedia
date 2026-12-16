-- Prove2me | solution 1 for GlobalTheory.T.norm_skewHermitianBasisVector_eq_sqrt_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:04:06.892151+00:00
-- url     : https://prove2.me/submissions/fbf932b1-7553-4dda-b3cd-6efcddb05c04

import Mathlib
import Definitions.hex_3a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSkewHermitianBasisVectorEqSqrtTwo
import Mathlib
import Definitions.hex_b4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsIdent
import Definitions.hex_69.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSkewHermitianBasisVectorEqSqrtTwoStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_92.hex_5c.Thm_GlobalTheory_CovTop_VolUp_FrameBox_norm_boxVec
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CovTop.VolUp GlobalTheory.CovTop.VolUp.FrameBox
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (Ψ : Finset (E →+* ℂ)) (d : Ψ → Fin r → ℝ) (z : Fin r), (∀ τ a, d τ a = 1 ∨ d τ a = -1) → ∀ k, ‖boxVec d z k‖ = √2 := by
  first | exact @GlobalTheory.CovTop.VolUp.FrameBox.norm_boxVec | exact GlobalTheory.CovTop.VolUp.FrameBox.norm_boxVec | (intros; apply GlobalTheory.CovTop.VolUp.FrameBox.norm_boxVec <;> assumption)
end _root_.GlobalTheory.T
