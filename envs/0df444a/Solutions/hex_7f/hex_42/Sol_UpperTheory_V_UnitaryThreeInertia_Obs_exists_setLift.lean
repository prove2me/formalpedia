-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Obs.exists_setLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:57:00.394775+00:00
-- url     : https://prove2.me/submissions/d3ecac32-47ac-4e8f-a0d0-787610d9ea9d

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_87.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TriangularConditionAtLOfFirstOrderDeformation
import Definitions.hex_ef.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtDeformD
import Definitions.hex_05.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtDeformU
import Definitions.hex_9f.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsSetLift
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right



set_option autoImplicit false
noncomputable section
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Obs
variable {O R N : Type} [CommRing O] [CommRing R] [IsLocalRing R] [Algebra O R] [AddCommGroup N] [Module O N]
  {D : Type} [Group D]
variable {ε : N →ₗ[O] R}
variable {O R R' : Type} [CommRing O] [CommRing R] [IsLocalRing R] [Algebra O R] [CommRing R'] [IsLocalRing R']
  [Algebra O R']
namespace UpperTheory.V.UnitaryThreeInertia.Obs
theorem _root_.solution {D : Type} [Group D] [TopologicalSpace D] (𝒜 : ℤ → Submodule O R) (p : R →ₐ[O] R')
    (hp : Function.Surjective p) (r : D →* GG 3 R') (hc : IsLocallyConstant (mats r))
    (hg : ∀ g, ∃ X, GrMat 𝒜 X ∧ X.map p = (r g).mat) :
    ∃ s : D → GG 3 R, (∀ g, GG.map (p : R →+* R') (s g) = r g) ∧ (IsLocallyConstant fun g => (s g).mat) ∧
      ∀ g, GrMat 𝒜 (s g).mat := by
  classical
  have hloc : IsLocalHom (p : R →+* R') := IsLocalHom.of_surjective _ hp
  let X : Matrix (Fin 3) (Fin 3) R' → Matrix (Fin 3) (Fin 3) R := fun M =>
    if hM : ∃ g, (r g).mat = M then Classical.choose (hg (Classical.choose hM)) else 0
  have hX : ∀ g, GrMat 𝒜 (X (r g).mat) ∧ (X (r g).mat).map (p : R →+* R') = (r g).mat := by
    intro g
    have hM : ∃ g', (r g').mat = (r g).mat := ⟨g, rfl⟩
    simp only [X, dif_pos hM]
    refine ⟨(Classical.choose_spec (hg (Classical.choose hM))).1, ?_⟩
    exact (Classical.choose_spec (hg (Classical.choose hM))).2.trans (Classical.choose_spec hM)
  have hdet : ∀ g, IsUnit (X (r g).mat).det := by
    intro g
    apply isUnit_of_map_unit (p : R →+* R')
    rw [RingHom.map_det, RingHom.mapMatrix_apply, (hX g).2]
    exact (Matrix.isUnit_iff_isUnit_det _).1 (r g).left.isUnit
  let s : D → GG 3 R := fun g => ⟨Matrix.nonsingInvUnit _ (hdet g), (r g).right⟩
  refine ⟨s, fun g => ?_, ?_, fun g => (hX g).1⟩
  · apply SemidirectProduct.ext
    · apply Units.ext
      change (GG.map (p : R →+* R') (s g)).mat = (r g).mat
      rw [GG.map_mat]
      exact (hX g).2
    · simp [s, GG.map]
  · exact hc.comp X
end UpperTheory.V.UnitaryThreeInertia.Obs
