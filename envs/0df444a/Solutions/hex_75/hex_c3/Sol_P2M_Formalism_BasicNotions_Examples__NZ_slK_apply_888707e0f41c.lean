-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_slK_apply_888707e0f41c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:53:17.367602+00:00
-- url     : https://prove2.me/submissions/7c43a99a-e2af-495b-9c93-fd3b4f125816

import Definitions.hex_01.hex_de.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ClassRecordRowDimensionZero
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialColumnsRamifiedTop
import Definitions.hex_5c.hex_c4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.ND
variable (K : Type) [Field K] [NumberField K] [StarRing K] (ι : Type) [Fintype ι] [DecidableEq ι]
variable {K ι} (σ : K →+* ℂ)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (x : ι → K) (c : ι) (y : Unit) : slK σ x c y = σ (x c) := rfl
end Formalism.BasicNotions.Examples₂.NZ
