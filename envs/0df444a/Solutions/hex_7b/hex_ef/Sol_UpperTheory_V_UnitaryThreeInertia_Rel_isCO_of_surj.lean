-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Rel.isCO_of_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:36:32.024413+00:00
-- url     : https://prove2.me/submissions/c9bc1c29-58a7-4fd3-9900-ed8cf9d3a5f7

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
namespace UpperTheory.V.UnitaryThreeInertia.Rel
theorem _root_.solution {O A B : Type} [CommRing O] [IsLocalRing O] [CommRing A] [Algebra O A] [IsLocalRing A]
    [IsLocalHom (algebraMap O A)] (hr : ∀ x : A, ∃ a : O, x - algebraMap O A a ∈ maximalIdeal A)
    [CommRing B] [Algebra O B] [Finite B] [Nontrivial B] (φ : A →ₐ[O] B) (hφ : Function.Surjective φ) :
    IsCO O B := by
  haveI : IsLocalRing B := IsLocalRing.of_surjective' (φ : A →+* B) hφ
  haveI : IsLocalHom (φ : A →+* B) := IsLocalHom.of_surjective _ hφ
  have hl : IsLocalHom (algebraMap O B) := by
    rw [← φ.comp_algebraMap]
    infer_instance
  refine { complete := inferInstance, isLocalHom := hl, res_surj := fun x => ?_ }
  obtain ⟨y, rfl⟩ := hφ x
  obtain ⟨a, ha⟩ := hr y
  refine ⟨a, ?_⟩
  have := map_nonunit (φ : A →+* B) _ ha
  simpa using this
end UpperTheory.V.UnitaryThreeInertia.Rel
