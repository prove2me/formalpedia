-- Prove2me | solution 2 for Formalism.CohomologicalDescent.BinaryFormsExample.iota_injective_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:45:04.908503+00:00
-- url     : https://prove2.me/submissions/ed178a94-f479-4179-874d-f8e71cbd6af4

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_11.hex_9b.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_depth_orthogonal_holds
import Theorems.hex_51.hex_fa.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_depth_span_holds
import Theorems.hex_15.hex_4a.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_iota_kernel_holds
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution : IotaInjective := by
  intro k V P R _ _ _ _ _ _ _ _ S B h hgen hnd n z hz
  apply hnd
  intro x
  have hx : x ∈ ⨆ n, LinearMap.range (S.mu n) := by
    rw [(depth_span_holds k V P R S).2.2.2.2.2.2 hgen]; trivial
  refine Submodule.iSup_induction (fun n => LinearMap.range (S.mu n))
    (motive := fun x => B x (S.mu n z) = 0) hx ?_ ?_ ?_
  · rintro n' _ ⟨z', rfl⟩
    by_cases hn : n' = n
    · subst hn; exact iota_kernel_holds k V P R S B h _ _ hz z'
    · exact depth_orthogonal_holds k V P R S B h n' n hn z' z
  · simp
  · intro x y hx hy; rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
end Formalism.CohomologicalDescent.BinaryFormsExample
