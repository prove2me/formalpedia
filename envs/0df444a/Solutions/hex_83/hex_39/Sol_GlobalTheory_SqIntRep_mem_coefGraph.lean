-- Prove2me | solution 1 for GlobalTheory.SqIntRep.mem_coefGraph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:36:43.139142+00:00
-- url     : https://prove2.me/submissions/c9c4d71a-5596-4b4d-bc2e-bbf7b04becc6

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Definitions.hex_61.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SchurOrthogonalityIndefiniteUnitaryGroup
import Definitions.hex_78.hex_35.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SchurOrthogonalitySquareIntegrable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace
open GlobalTheory
open GlobalTheory.SqIntRep
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type} [Group G] [MeasurableSpace G] {μ : Measure G}
omit [Group G]
namespace GlobalTheory.SqIntRep
theorem _root_.solution {π : G → (H →L[ℂ] H)} {w : H} {p : WithLp 2 (H × Lp ℂ 2 μ)} :
    p ∈ coefGraph μ π w ↔ (p.snd : G → ℂ) =ᵐ[μ] fun g => ⟪w, π g p.fst⟫_ℂ := Iff.rfl
end GlobalTheory.SqIntRep
