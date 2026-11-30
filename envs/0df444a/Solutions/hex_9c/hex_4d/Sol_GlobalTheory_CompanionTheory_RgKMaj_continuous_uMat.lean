-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgKMaj.continuous_uMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:01:22.013345+00:00
-- url     : https://prove2.me/submissions/a3d8f4be-2416-4705-a634-140dc8a3186e

import Mathlib
import Definitions.hex_6a.hex_15.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_LineFacts
import Definitions.hex_b5.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_MaximalCompactStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgKMaj
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.CompanionTheory.RgKMaj
theorem _root_.solution : Continuous (fun g : Formalism.REAL.UJ ε => Formalism.MainNotions.S.umat g) :=
  Units.continuous_val.comp continuous_subtype_val
end GlobalTheory.CompanionTheory.RgKMaj
