-- Prove2me | solution 1 for PositivityTheory.Xgf.complexEmbedding_conjugate_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:39:11.754317+00:00
-- url     : https://prove2.me/submissions/052c3195-e794-4069-bd3c-00e7185097af

import Definitions.hex_d1.hex_4e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestMore
import Definitions.hex_7c.hex_e1.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsIntegerNearConjVector
import Definitions.hex_75.hex_3b.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsIntegralPosDefPerturbation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgf
namespace PositivityTheory.Xgf
theorem _root_.solution {E : Type} [Field E] (τ : E →+* ℂ) :
    ComplexEmbedding.conjugate (ComplexEmbedding.conjugate τ) = τ := star_star τ
end PositivityTheory.Xgf
