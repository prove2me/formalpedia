-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.conjCompat_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:41:56.414118+00:00
-- url     : https://prove2.me/submissions/b21c46cd-1cda-49e9-8f39-e4fc89dbb840

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_83.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSphereMeanEqOfFrameNormEq
import Definitions.hex_59.hex_5c.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfA
import Theorems.hex_be.hex_07.Thm_PositivityTheory_UnitarySelfGeneration_FrameHeightScaling_frameNorm_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField MeasureTheory GlobalTheory.ChowHt GlobalTheory.HeightUnique ReciprocityTheory.MultiplicativeHeights
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.FrameHeightScaling
namespace PositivityTheory.UnitarySelfGeneration.FrameHeightScaling
theorem _root_.solution {F : Type} [Field F] {N : ℕ} {A : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ σ, (A σ).det ≠ 0) (h : ConjCompat A) {c : ℂ} (hc : c ≠ 0) : ConjCompat fun σ => c • A σ := fun σ x => by
  rw [frameNorm_smul (hA _) hc, frameNorm_smul (hA _) hc, h σ x]
end PositivityTheory.UnitarySelfGeneration.FrameHeightScaling
