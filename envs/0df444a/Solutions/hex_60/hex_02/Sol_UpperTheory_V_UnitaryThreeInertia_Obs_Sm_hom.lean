-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Obs.Sm.hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:20:01.063738+00:00
-- url     : https://prove2.me/submissions/f9479dcd-9ade-40a4-aab4-00748e1d7f55

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_87.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TriangularConditionAtLOfFirstOrderDeformation
import Definitions.hex_ef.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtDeformD
import Definitions.hex_05.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtDeformU
import Definitions.hex_9f.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsSetLift
import Theorems.hex_e3.hex_2b.Thm_UpperTheory_V_UnitaryThreeInertia_Obs_act_neg
import Theorems.hex_55.hex_43.Thm_UpperTheory_V_UnitaryThreeInertia_Obs_Sm_ex_add
import Theorems.hex_da.hex_65.Thm_UpperTheory_V_UnitaryThreeInertia_Obs_Sm_conj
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
variable (h : Sm ε) (η : D →* ℤˣ) (Ψ : D →* Oˣ)
namespace UpperTheory.V.UnitaryThreeInertia.Obs
namespace Sm
theorem _root_.solution (s : D → GG 3 R) (hs : ∀ g, (s g).right = η g)
    (hr : ∀ g, EntIn (maximalIdeal R) ((s g).mat - ((r0 η Ψ g).mat).map (algebraMap O R)))
    (b : D → Matrix (Fin 3) (Fin 3) N)
    (hK : ∀ g g', s g * s g' = h.ex (act η Ψ g (b g') - b (g * g') + b g) * s (g * g')) :
    ∃ r : D →* GG 3 R, ∀ g, r g = h.ex (-b g) * s g := by
  have h0 : h.ex 0 = 1 := by
    have e := h.ex_add 0 0
    rw [add_zero] at e
    simpa using e
  have hact1 : ∀ Y : Matrix (Fin 3) (Fin 3) N, act η Ψ 1 Y = Y := by
    intro Y
    ext a b
    simp [act]
  refine ⟨{ toFun := fun g => h.ex (-b g) * s g, map_one' := ?_, map_mul' := ?_ }, fun g => rfl⟩
  · have e := hK 1 1
    rw [mul_one, hact1, sub_add_cancel] at e
    have e' : s 1 = h.ex (b 1) := mul_right_cancel e
    show h.ex (-b 1) * s 1 = 1
    rw [e', ← h.ex_add, neg_add_cancel, h0]
  · intro g g'
    show h.ex (-b (g * g')) * s (g * g') = h.ex (-b g) * s g * (h.ex (-b g') * s g')
    rw [mul_assoc, ← mul_assoc (s g), h.conj η Ψ g (s g) (hs g) (hr g), mul_assoc, hK g g', ← mul_assoc,
      ← mul_assoc, ← h.ex_add, ← h.ex_add, act_neg]
    congr 2
    abel
end Sm
end UpperTheory.V.UnitaryThreeInertia.Obs
