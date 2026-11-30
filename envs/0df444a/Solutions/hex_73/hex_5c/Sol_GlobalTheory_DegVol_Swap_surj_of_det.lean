-- Prove2me | solution 1 for GlobalTheory.DegVol.Swap.surj_of_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:32:55.287154+00:00
-- url     : https://prove2.me/submissions/cff9f5f7-edc2-45cd-a07c-250479551f72

import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_33.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UEmbMulPEl
import Definitions.hex_b5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueCommonStabilizerEqRadicalLeviMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.Swap
open GlobalTheory.Amp.Swap
variable {k r j : ℕ}
namespace GlobalTheory.DegVol.Swap
theorem _root_.solution {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] E)
    (h : LinearMap.det L = 1) : Function.Surjective L :=
  (LinearMap.equivOfDetNeZero L (by rw [h]; exact one_ne_zero)).surjective
end GlobalTheory.DegVol.Swap
