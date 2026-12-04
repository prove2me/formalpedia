-- Prove2me | solution 1 for Formalism.L2.DIV.Test3.tZs3_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:50:00.321093+00:00
-- url     : https://prove2.me/submissions/213c3441-d0aa-4f96-967c-75e00dce67c6

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
import Theorems.hex_f6.hex_d3.Thm_Formalism_L2_DIV_Test3_tD_stable
import Theorems.hex_15.hex_8c.Thm_Formalism_L2_DIV_Test_tZs_stable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Test3
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Col Formalism.L2.NCov Formalism.L2.DIV Formalism.L2.DIV.Test
namespace Formalism.L2.DIV.Test3
theorem _root_.solution : tZs3.Stable := by
  have h2 := tZs_stable
  show (∀ t i, _) ∧ ∀ j t i, _
  refine ⟨fun t i => ?_, fun j t i => ?_⟩
  · rcases i with (q | k) | g
    · exact h2.1 t (Sum.inl q)
    · exact Submodule.map_le_iff_le_comap.mpr (tD_stable k)
    · exact h2.1 t (Sum.inr g)
  · rcases i with (q | k) | g
    · exact h2.2 j t (Sum.inl q)
    · exact Submodule.map_le_iff_le_comap.mpr (tD_stable k)
    · exact h2.2 j t (Sum.inr g)
end Formalism.L2.DIV.Test3
