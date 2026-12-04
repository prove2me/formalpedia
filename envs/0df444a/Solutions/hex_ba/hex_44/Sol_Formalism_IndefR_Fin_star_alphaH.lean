-- Prove2me | solution 1 for Formalism.IndefR.Fin.star_alphaH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:29:26.065272+00:00
-- url     : https://prove2.me/submissions/6d167689-b976-4e94-b6d7-8421eccb0dcc

import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_0e.hex_80.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplit
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_a9.hex_72.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Ranks}
namespace Formalism.IndefR.Fin
theorem _root_.solution (H : Host R) : (letI := H.cmStar; star (alphaH H)) = 1 - alphaH H := by
  rw [Formalism.BasicNotions.Examples₂.star_eq_conj]
  unfold alphaH
  rw [map_div₀, map_add, map_one, Formalism.MainNotions.UnusedSlot33.HK.conj_b]
  have h2 : H.conj (2 : H.E) = 2 := map_ofNat _ 2
  rw [h2]
  ring
end Formalism.IndefR.Fin
