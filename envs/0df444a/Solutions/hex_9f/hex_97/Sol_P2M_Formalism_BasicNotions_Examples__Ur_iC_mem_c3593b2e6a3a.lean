-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__Ur_iC_mem_c3593b2e6a3a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:37:41.49303+00:00
-- url     : https://prove2.me/submissions/523c24a2-e200-4ed5-85f9-f85e52834f1a

import Mathlib
import Definitions.hex_3f.hex_90.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrRing
import Theorems.hex_83.hex_18.Thm_P2M_Formalism_BasicNotions_Examples__Ur_iC_alg_9b12d021d70a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.Ur
open Polynomial IsLocalRing
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
variable (M : Subfield C)
namespace Formalism.BasicNotions.Examples₂.Ur
theorem _root_.solution (x : FractionRing (ball M)) : iC M x ∈ M := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := ball M) x
  rw [map_div₀, iC_alg, iC_alg]; exact div_mem a.2.1 b.2.1
end Formalism.BasicNotions.Examples₂.Ur
