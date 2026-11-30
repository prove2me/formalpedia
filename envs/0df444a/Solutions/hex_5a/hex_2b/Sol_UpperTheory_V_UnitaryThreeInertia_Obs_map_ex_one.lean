-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Obs.map_ex_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:57:13.237123+00:00
-- url     : https://prove2.me/submissions/f963ad67-7193-48d2-944a-407ec84ca740

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_87.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TriangularConditionAtLOfFirstOrderDeformation
import Definitions.hex_ef.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtDeformD
import Definitions.hex_05.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtDeformU
import Definitions.hex_9f.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsSetLift
import Theorems.hex_44.hex_f6.Thm_UpperTheory_V_UnitaryThreeInertia_Obs_Sm_ex_mat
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
theorem _root_.solution {N : Type} [AddCommGroup N] [Module O N] {ε : N →ₗ[O] R}
    (h : Sm ε) (p : R →ₐ[O] R') (e : ∀ y, p (ε y) = 0)
    (Y : Matrix (Fin 3) (Fin 3) N) : GG.map (p : R →+* R') (h.ex Y) = 1 := by
  apply SemidirectProduct.ext
  · apply Units.ext
    change (GG.map (p : R →+* R') (h.ex Y)).mat = (1 : GG 3 R').mat
    rw [GG.map_mat, h.ex_mat, Matrix.map_add _ (map_add _),
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_map]
    have h0 : Y.map ((p : R →+* R') ∘ ε) = 0 := by
      ext a b
      simp [e]
    rw [h0, add_zero]
    rfl
  · simp [Sm.ex, GG.map]
end UpperTheory.V.UnitaryThreeInertia.Obs
