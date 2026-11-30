-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.BData.integral_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:36:13.880044+00:00
-- url     : https://prove2.me/submissions/689b162d-541d-4cd2-8532-455565547d32

import Definitions.hex_84.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FramedTwoCoboundaries
import Definitions.hex_49.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_IdempotentIntegrableOfCoeff
import Theorems.hex_b3.hex_af.Thm_Formalism_MainNotions_LeviCoordinates_cayleyEmbedding_measurable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
open Formalism.MainNotions.LeviCoordinates.BData
variable {X : BData}
namespace Formalism.MainNotions.LeviCoordinates.BData
theorem _root_.solution {P : Mat X.k X.r} {ε : Fin (2 * X.r + X.k + 1) → Bool} (hP : IsCayleyU X.k X.r ε P) {c : ℝ≥0∞}
    (hμ : X.μG = c • (Formalism.REAL.muG ε).map (cayleyEmbedding P)) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Formalism.QuantumDeterminants.Mt X.k X.r → E) :
    ∫ x, F x ∂X.μG = c.toReal • ∫ g, F (cayleyEmbedding P g) ∂(Formalism.REAL.muG ε) := by
  rw [hμ, integral_smul_measure, (cayleyEmbedding_measurable hP).integral_map]
end Formalism.MainNotions.LeviCoordinates.BData
