-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Obs.exists_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:56:56.882181+00:00
-- url     : https://prove2.me/submissions/5a6b183f-5993-48ef-8b6c-978bd6ee81c8

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_87.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TriangularConditionAtLOfFirstOrderDeformation
import Definitions.hex_ef.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtDeformD
import Definitions.hex_05.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtDeformU
import Definitions.hex_9f.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsSetLift
import Theorems.hex_1b.hex_1f.Thm_UpperTheory_V_UnitaryThreeInertia_Obs_Sm_eq_ex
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
theorem _root_.solution (𝒜 : ℤ → Submodule O R) [GradedAlgebra 𝒜] (p : R →ₐ[O] R') (j : ℤ)
    (hw : ∀ x ∈ RingHom.ker p, x ∈ 𝒜 j) (h : Sm (incl O (RingHom.ker p))) (x y : GG 3 R)
    (e : GG.map (p : R →+* R') x = GG.map (p : R →+* R') y) (hg : GrMat 𝒜 (x * y⁻¹).mat) :
    ∃ Y : Matrix (Fin 3) (Fin 3) (RingHom.ker p), x = h.ex Y * y ∧ ∀ a b, wt a b ≠ j → Y a b = 0 := by
  classical
  set z := x * y⁻¹ with hz
  have hz1 : GG.map (p : R →+* R') z = 1 := by
    rw [hz, map_mul, map_inv, e, mul_inv_cancel]
  have hright : z.right = 1 := by
    have := congrArg SemidirectProduct.right hz1
    simpa [GG.map] using this
  have hmat : z.mat.map (p : R →+* R') = 1 := by
    have := congrArg GG.mat hz1
    rwa [GG.map_mat] at this
  have hker : ∀ a b, (z.mat - 1) a b ∈ RingHom.ker p := by
    intro a b
    rw [RingHom.mem_ker]
    have hab := congrFun (congrFun hmat a) b
    simp only [Matrix.map_apply, RingHom.coe_coe] at hab
    rw [Matrix.sub_apply, map_sub, hab]
    by_cases hab' : a = b
    · subst hab'
      simp
    · simp [Matrix.one_apply, hab']
  let Y : Matrix (Fin 3) (Fin 3) (RingHom.ker p) := fun a b => ⟨(z.mat - 1) a b, hker a b⟩
  have hY : z.mat = 1 + Y.map (incl O (RingHom.ker p)) := by
    ext a b
    change z.mat a b = (1 : Matrix (Fin 3) (Fin 3) R) a b + (z.mat a b - (1 : Matrix (Fin 3) (Fin 3) R) a b)
    abel
  refine ⟨Y, ?_, ?_⟩
  · rw [← h.eq_ex hright hY, hz, inv_mul_cancel_right]
  · intro a b hab
    apply Subtype.ext
    show (z.mat - 1) a b = 0
    have h1 : (z.mat - 1) a b ∈ 𝒜 j := hw _ (hker a b)
    have h2 : (z.mat - 1) a b ∈ 𝒜 (wt a b) := by
      rw [Matrix.sub_apply]
      refine Submodule.sub_mem _ (hg a b) ?_
      rw [Matrix.one_apply]
      split_ifs with hab'
      · subst hab'
        simpa [wt] using SetLike.one_mem_graded 𝒜
      · exact Submodule.zero_mem _
    rw [← DirectSum.decompose_of_mem_same 𝒜 h1]
    exact DirectSum.decompose_of_mem_ne 𝒜 h2 hab
end UpperTheory.V.UnitaryThreeInertia.Obs
