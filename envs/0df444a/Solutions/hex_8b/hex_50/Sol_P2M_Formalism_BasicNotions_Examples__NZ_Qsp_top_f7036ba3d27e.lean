-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_Qsp_top_f7036ba3d27e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:21:40.74998+00:00
-- url     : https://prove2.me/submissions/956331c0-8440-4a28-9cb1-fad3160320f0

import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_10.hex_1a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowA
import Definitions.hex_ea.hex_97.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowB
import Theorems.hex_75.hex_d7.Thm_P2M_Formalism_BasicNotions_Examples__NZ_baseSubspace_top_of_identity_34d7895f7db7
import Theorems.hex_c0.hex_84.Thm_P2M_Formalism_BasicNotions_Examples__NZ_Usp_bot_5a81d37b59c9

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
open NumberField IsDedekindDomain Formalism.BasicNotions
variable {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  [FiniteDimensional ℂ EE] (S : RowSide D EE)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution {μ} (he : S.eOp μ = LinearMap.id) (hi : Function.Injective (S.iota μ)) : S.Qsp μ = ⊤ := by
  unfold RowSide.Qsp; rw [baseSubspace_top_of_identity S he, Usp_bot S he hi, Submodule.bot_orthogonal_eq_top, inf_top_eq]
end Formalism.BasicNotions.Examples₂.NZ
