-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__ND_forms2_ipC_3222f47fee96
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:51.953643+00:00
-- url     : https://prove2.me/submissions/c0e82a32-a79d-42ca-97e5-d8b971a03554

import Definitions.hex_82.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialLocalDataRank
import Definitions.hex_04.hex_0d.Def_Formalism_CyclotomicNorms_StatementT
import Definitions.hex_0f.hex_51.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UnitDivisorGood
import Theorems.hex_cd.hex_31.Thm_P2M_Formalism_BasicNotions_Examples__ND_forms1_ipC_ab89ea414b92


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.ND
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (Tau : Type) [Fintype Tau]
variable (Tau : Type) [Fintype Tau] (T : ℕ) [hT : Fact T.Prime]
  {LL : Type} [Field LL] [NumberField LL] [StarRing LL] (embLL : LL →+* ℂ)
  (Pl : Rows.Places LL) (hTau : Fintype.card Tau = R0.f) (Dst : ℝ) (hD : 0 < Dst)
namespace Formalism.BasicNotions.Examples₂.ND
theorem _root_.solution (φ ψ : FU) :
    (forms2 Tau T embLL Pl hTau Dst hD).ipC 0 φ ψ = starRingEnd ℂ (φ () ()) * ψ () () :=
  forms1_ipC Tau T embLL Pl hTau Dst hD φ ψ
end Formalism.BasicNotions.Examples₂.ND
