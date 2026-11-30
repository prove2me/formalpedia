-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Rel.max_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:42:47.322415+00:00
-- url     : https://prove2.me/submissions/716ce926-553a-4044-91b9-cf28ef0d8c6d

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_57.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_RelAlg
import Theorems.hex_a3.hex_87.Thm_UpperTheory_V_UnitaryThreeInertia_Rel_mem_max_of_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Rel
variable {O A : Type} [CommRing O] [IsLocalRing O] [CommRing A] [Algebra O A] [IsCO O A]
  (𝒜 : ℤ → Submodule O A) [GradedAlgebra 𝒜]
namespace UpperTheory.V.UnitaryThreeInertia.Rel
theorem _root_.solution [Finite A] : (maximalIdeal A).IsHomogeneous 𝒜 := by
  classical
  intro j x hx
  by_cases hj : j = 0
  · subst hj
    by_cases h0 : (0 : ℤ) ∈ (DirectSum.decompose 𝒜 x).support
    · have h := DirectSum.sum_support_decompose 𝒜 x
      rw [← Finset.add_sum_erase _ _ h0] at h
      rw [eq_sub_of_add_eq h]
      exact sub_mem hx (Ideal.sum_mem _ fun i hi => mem_max_of_ne 𝒜 (Finset.ne_of_mem_erase hi) (SetLike.coe_mem _))
    · rw [DFinsupp.notMem_support_iff.1 h0]
      exact zero_mem _
  · exact mem_max_of_ne 𝒜 hj (SetLike.coe_mem _)
end UpperTheory.V.UnitaryThreeInertia.Rel
