-- Prove2me | solution 1 for GroundTheory.Brauer.SkolemNoether.Twist.map_val
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T07:56:59.708048+00:00
-- url     : https://prove2.me/submissions/61212ac5-a1ae-458f-a293-7010b4e1d7aa

import Mathlib
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_58.hex_b7.Def_GroundTheory_Brauer_SkolemNoether
import Theorems.hex_c7.hex_43.Thm_GroundTheory_Brauer_SkolemNoether_bimoduleHom_tmul
import Theorems.hex_bb.hex_93.Thm_GroundTheory_Brauer_SkolemNoether_Twist_val_smul
import Theorems.hex_f4.hex_b8.Thm_GroundTheory_Brauer_SkolemNoether_Twist_val_of
import Theorems.hex_e6.hex_46.Thm_GroundTheory_Brauer_SkolemNoether_Twist_of_val
import Theorems.hex_53.hex_1f.Thm_GroundTheory_Brauer_tensorCSA_carrier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Brauer.tensorCSA_carrier


attribute [local simp] GroundTheory.Brauer.SkolemNoether.Twist.val_of
attribute [local simp] GroundTheory.Brauer.SkolemNoether.Twist.of_val

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Brauer
open TensorProduct
open GroundTheory.Brauer.SkolemNoether
variable {K A B : Type*} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]
open GroundTheory.Brauer.SkolemNoether.Twist
variable (f : B →ₐ[K] A)
variable {f} {g : B →ₐ[K] A}
namespace GroundTheory.Brauer.SkolemNoether.Twist
theorem _root_.solution (φ : Twist f →ₗ[A ⊗[K] Bᵐᵒᵖ] Twist g) (x : A) :
    (φ (of f x)).val = x * (φ (of f 1)).val := by
  have hx : of f x = (x ⊗ₜ[K] (1 : Bᵐᵒᵖ)) • of f 1 := by
    change x = bimoduleHom f (x ⊗ₜ[K] (1 : Bᵐᵒᵖ)) 1
    simp [bimoduleHom_tmul]
  rw [hx, map_smul, val_smul, bimoduleHom_tmul]
  simp
end GroundTheory.Brauer.SkolemNoether.Twist
