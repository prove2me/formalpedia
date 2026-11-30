-- Prove2me | solution 1 for GlobalTheory.T.center_monoidAlgebra_le_span_centralIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:07:09.817463+00:00
-- url     : https://prove2.me/submissions/4b09313c-2a6f-4a3f-84d8-7b76767ff447

import Mathlib
import Definitions.hex_7c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CenterMonoidAlgebraLeSpanCentralIntegral
import Mathlib
import Definitions.hex_12.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CenterMonoidAlgebraLeSpanCentralIntegralStatement
import Theorems.hex_26.hex_05.Thm_GlobalTheory_GroupAlg_center_mem_span_classSums


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R G : Type) [CommRing R] [Group G] [Finite G] (z : MonoidAlgebra R G), z ∈ Subalgebra.center R (MonoidAlgebra R G) → z ∈ Submodule.span R ((MonoidAlgebra.mapRingHom G (Int.castRingHom R)) '' {c : MonoidAlgebra ℤ G | ∀ a, c * a = a * c}) := by
  first | exact @GlobalTheory.GroupAlg.center_mem_span_classSums | exact GlobalTheory.GroupAlg.center_mem_span_classSums | (intros; apply GlobalTheory.GroupAlg.center_mem_span_classSums <;> assumption)
end _root_.GlobalTheory.T
