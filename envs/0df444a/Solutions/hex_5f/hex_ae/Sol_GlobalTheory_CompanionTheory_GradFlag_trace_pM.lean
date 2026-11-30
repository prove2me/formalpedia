-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GradFlag.trace_pM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:17:23.476429+00:00
-- url     : https://prove2.me/submissions/7a58fa48-d84f-4a08-84a8-18312389667e

import Mathlib
import Definitions.hex_6a.hex_15.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_LineFacts
import Definitions.hex_76.hex_81.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FlagFacts
import Theorems.hex_87.hex_24.Thm_GlobalTheory_CompanionTheory_GradFlag_isProj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GradFlag
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.N.S
variable {n : ℕ} {ε : Fin n → Bool} {A : Matrix (Fin n) (Fin n) ℂ}
namespace GlobalTheory.CompanionTheory.GradFlag
theorem _root_.solution (h : A * A * A = A) : Matrix.trace (pM A) = (rk A : ℂ) := by
  have := (isProj h).trace
  rw [Matrix.trace_toLin'_eq] at this
  exact this
end GlobalTheory.CompanionTheory.GradFlag
