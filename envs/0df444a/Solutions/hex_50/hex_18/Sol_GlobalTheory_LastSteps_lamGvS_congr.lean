-- Prove2me | solution 1 for GlobalTheory.LastSteps.lamGvS_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:44:07.489619+00:00
-- url     : https://prove2.me/submissions/09791b32-b9a0-4c82-8a2c-969bb33fc4d2

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Theorems.hex_a8.hex_8b.Thm_GlobalTheory_LastSteps_redP_add_q
import Theorems.hex_c9.hex_ff.Thm_GlobalTheory_LastSteps_blocks_congr
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add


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
theorem _root_.solution {k₀ r t j : ℕ} {M Z : ℕ → ℕ → E} (hM : ∀ p p', p < r + j * t → p' < r + j * t → IntAt P (M p p'))
    (hZ : ∀ p p', IntAt P (Z p p')) :
    LocE.lamGvS ψ₀ χ k₀ r t j (fun p p' => M p p' + (qOf P : E) * Z p p') = LocE.lamGvS ψ₀ χ k₀ r t j M := by
  unfold LocE.lamGvS
  rw [blocks_congr χ hM hZ, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    add_add_add_comm, ← mul_add, redP_add_q ((intAt_sum _ fun _ _ => hZ _ _).add (intAt_sum _ fun _ _ => hZ _ _))]
end GlobalTheory.LastSteps
