-- Prove2me | solution 1 for GlobalTheory.LastSteps.lamGv_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:44:14.35015+00:00
-- url     : https://prove2.me/submissions/d6865e7f-fc5c-4292-9861-b87b0791ebe8

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Theorems.hex_a8.hex_8b.Thm_GlobalTheory_LastSteps_redP_add_q
import Theorems.hex_c9.hex_ff.Thm_GlobalTheory_LastSteps_blocks_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TopStep GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
noncomputable section
open GlobalTheory GlobalTheory.LastSteps
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
  (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ)
omit [StarRing E]
namespace GlobalTheory.LastSteps
theorem _root_.solution {r t j : ℕ} {M Z : ℕ → ℕ → E} (hM : ∀ p p', p < r + j * t → p' < r + j * t → IntAt P (M p p'))
    (hZ : ∀ p p', IntAt P (Z p p')) :
    LocE.lamGv ψ₀ χ r t j (fun p p' => M p p' + (qOf P : E) * Z p p') = LocE.lamGv ψ₀ χ r t j M := by
  unfold LocE.lamGv
  rw [blocks_congr χ hM hZ, Finset.sum_add_distrib, ← Finset.mul_sum, redP_add_q (intAt_sum _ fun _ _ => hZ _ _)]
end GlobalTheory.LastSteps
