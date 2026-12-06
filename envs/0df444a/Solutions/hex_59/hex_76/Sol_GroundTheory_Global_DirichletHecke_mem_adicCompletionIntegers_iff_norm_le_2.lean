-- Prove2me | solution 2 for GroundTheory.Global.DirichletHecke.mem_adicCompletionIntegers_iff_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:43:18.347314+00:00
-- url     : https://prove2.me/submissions/22ef3701-09a0-421f-b064-732112218dca

import Mathlib
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {v : HeightOneSpectrum (𝓞 ℚ)}
namespace GroundTheory.Global.DirichletHecke
theorem _root_.solution (x : v.adicCompletion ℚ) :
    x ∈ v.adicCompletionIntegers ℚ ↔ ‖padicRingEquiv v x‖ ≤ 1 :=
  ⟨fun h ↦ (PadicInt.mem_subring_iff _).1
    ((Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn v).mapsTo h),
    mem_adicCompletionIntegers_of_norm_le v⟩
end GroundTheory.Global.DirichletHecke
