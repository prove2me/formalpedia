-- Prove2me | solution 1 for GlobalTheory.GalTw.coeffAutFixesCMConjugatesAndBase_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:16:15.014129+00:00
-- url     : https://prove2.me/submissions/e0192f7b-6714-4795-8eac-76dd86f591f4

import Mathlib
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_b1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_XLaterHarmonicNotMemSpan
import Definitions.hex_47.hex_09.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsNabTwist
import Definitions.hex_06.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortSeriesValueTwistedEqConjugateValue
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GalTw
open GlobalTheory GlobalTheory.GalTw
namespace GlobalTheory.GalTw
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : Host E} {l : Level H} {c : Coeff l} {ta : c.F ≃+* c.F} (h : Fixes c ta) : Fixes c ta.symm :=
  ⟨fun τ a => (ta.symm_apply_eq).2 (h.emb τ a).symm, fun a => (ta.symm_apply_eq).2 (h.base a).symm⟩
end GlobalTheory.GalTw
