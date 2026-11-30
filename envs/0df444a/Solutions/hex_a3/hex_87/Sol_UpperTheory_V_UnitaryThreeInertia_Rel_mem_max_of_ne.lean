-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Rel.mem_max_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:28:54.465804+00:00
-- url     : https://prove2.me/submissions/cd1926f2-39a5-4045-888b-b2a6bddc935b

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_57.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_RelAlg
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Rel
variable {O A : Type} [CommRing O] [IsLocalRing O] [CommRing A] [Algebra O A] [IsCO O A]
  (𝒜 : ℤ → Submodule O A) [GradedAlgebra 𝒜]
namespace UpperTheory.V.UnitaryThreeInertia.Rel
theorem _root_.solution [Finite A] {j : ℤ} (hj : j ≠ 0) {x : A} (hx : x ∈ 𝒜 j) : x ∈ maximalIdeal A := by
  obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => x ^ n
  have ha : x ^ a ∈ 𝒜 (a • j) := SetLike.pow_mem_graded a hx
  have hb : x ^ a ∈ 𝒜 (b • j) := by rw [h]; exact SetLike.pow_mem_graded b hx
  have hne : a • j ≠ b • j := fun e => hab (by
    simp only [nsmul_eq_mul] at e
    exact_mod_cast mul_right_cancel₀ hj e)
  have h0 : x ^ a = 0 := by
    rw [← DirectSum.decompose_of_mem_same 𝒜 hb, DirectSum.decompose_of_mem_ne 𝒜 ha hne]
  intro hu
  exact (hu.pow a).ne_zero h0
end UpperTheory.V.UnitaryThreeInertia.Rel
