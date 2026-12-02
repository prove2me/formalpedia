-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.iota_injective_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T07:21:49.235561+00:00
-- url     : https://prove2.me/submissions/b3195108-665b-4c5b-bc9c-946bb30ea56a

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_15.hex_4a.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_iota_kernel_holds
import Theorems.hex_11.hex_9b.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_depth_orthogonal_holds
import Theorems.hex_51.hex_fa.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_depth_span_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization

theorem solution : IotaInjective := by
  intro k V P R _ _ _ _ _ _ _ _ S B hB hG hnd n z hz
  apply hnd
  intro x
  have htop := (depth_span_holds k V P R S).2.2.2.2.2.2 hG
  have hx : x ∈ ⨆ n, LinearMap.range (S.mu n) := by rw [htop]; exact Submodule.mem_top
  refine Submodule.iSup_induction (fun n => LinearMap.range (S.mu n))
    (motive := fun x => B x (S.mu n z) = 0) hx (fun n' x hx => ?_) (by simp)
    (fun x y hx hy => by rw [map_add, LinearMap.add_apply, hx, hy, add_zero])
  obtain ⟨z', rfl⟩ := hx
  by_cases hn : n' = n
  · subst hn
    exact iota_kernel_holds k V P R S B hB n' (S.mu n' z) hz z'
  · exact depth_orthogonal_holds k V P R S B hB n' n hn z' z

