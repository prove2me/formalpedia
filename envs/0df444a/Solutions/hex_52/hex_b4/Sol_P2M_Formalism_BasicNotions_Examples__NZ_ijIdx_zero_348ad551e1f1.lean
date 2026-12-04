-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_ijIdx_zero_348ad551e1f1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:49:01.949432+00:00
-- url     : https://prove2.me/submissions/1917f5e4-9fff-43fb-a75b-c44cdb709d92

import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_f9.hex_6f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_DivXExample
import Definitions.hex_ea.hex_97.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowB
import Definitions.hex_33.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowC
import Definitions.hex_5b.hex_a4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowD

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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (D : D7)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution {D : D7} (X : DivX D) (μ j w) (h : (X.MjH j).L = Idx.thTj X μ j) : Idx.IjIdx X μ j w = 0 := by
  unfold Idx.IjIdx Formalism.HermitianLatticesTheory.lidx
  rw [h]; exact sub_self _
end Formalism.BasicNotions.Examples₂.NZ
