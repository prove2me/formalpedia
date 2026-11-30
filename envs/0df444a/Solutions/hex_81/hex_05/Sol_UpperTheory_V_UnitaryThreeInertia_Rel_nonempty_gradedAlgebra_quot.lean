-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Rel.nonempty_gradedAlgebra_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:37:43.10698+00:00
-- url     : https://prove2.me/submissions/3fe11f39-e613-45bf-889e-f2767f68d8fd

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_57.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_RelAlg
import Theorems.hex_ed.hex_1f.Thm_UpperTheory_V_UnitaryThreeInertia_Rel_nonempty_gradedAlgebra_map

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
theorem _root_.solution {B : Type} [CommRing B] [Algebra O B] (φ : A →ₐ[O] B)
    (hφ : Function.Surjective φ) (hk : (RingHom.ker φ).IsHomogeneous 𝒜) :
    Nonempty (GradedAlgebra fun j => (𝒜 j).map φ.toLinearMap) := by
  classical
  refine nonempty_gradedAlgebra_map 𝒜 (GradedAlgebra.proj 𝒜) (fun j x hx => DirectSum.decompose_of_mem_same 𝒜 hx)
    (fun i j h x hx => DirectSum.decompose_of_mem_ne 𝒜 hx h) φ (fun j x hx => hk j hx) ?_
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := hφ y
  rw [← DirectSum.sum_support_decompose 𝒜 x, map_sum]
  exact Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j ⟨_, SetLike.coe_mem _, rfl⟩
end UpperTheory.V.UnitaryThreeInertia.Rel
