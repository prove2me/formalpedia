-- Prove2me | solution 3 for GlobalTheory.Theta0MeanCompare.setting_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:12:06.479487+00:00
-- url     : https://prove2.me/submissions/01fc9657-984c-46e9-9da6-d1df955bd5ec

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignedLogMeans
import Definitions.hex_ad.hex_08.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AbsoluteLogMeanBounds
import Definitions.hex_d0.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitPosMeanOfPositivePart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Theta0MeanCompare
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric GlobalTheory.Glob.IntegralWittCoefficients GlobalTheory.IndefiniteRowSideFullHecke
theorem solution (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (M : IntermediateField ℚ ℂ)
    (t : (M →ₐ[ℚ] ℂ) → ℂ) : SignedLogMeans.HidaSetting D cc δ M t ↔ AbsoluteLogMeanBounds.HidaSetting D cc δ M t := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold SignedLogMeans.HidaSetting; try unfold AbsoluteLogMeanBounds.HidaSetting; first | tauto | simp_all | grind | aesop)
