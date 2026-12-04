-- Prove2me | solution 1 for Formalism.L2.Col.cLL_of_mem_FQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:25:38.747545+00:00
-- url     : https://prove2.me/submissions/356f556c-09bb-4362-b6c7-78fa600e44f6

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_f5.hex_58.Def_Formalism_LocalToGlobal_UnitaryNorms_RealPl
import Definitions.hex_d8.hex_ad.Def_Formalism_LocalToGlobal_UnitaryNorms_ExistsCycAct
import Definitions.hex_c1.hex_75.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Inertia
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_9a.hex_75.Def_Formalism_LocalToGlobal_Columns_BaseHost
import Theorems.hex_94.hex_0c.Thm_Formalism_L2_Col_conj_FQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV Formalism.FrobeniusOrbits
namespace Formalism.L2.Col
theorem _root_.solution {φ₁ : Formalism.HC.Frame} (H : Formalism.HC.HostRaw φ₁) (ι : Qb →+* ℂ) (y : H.EQ) (hy : (y : Qb) ∈ H.FQ) : cLL ι H.EQ y = y :=
  Subtype.ext ((cLL_coe ι _ y).trans (conj_FQ H ι hy))
end Formalism.L2.Col
