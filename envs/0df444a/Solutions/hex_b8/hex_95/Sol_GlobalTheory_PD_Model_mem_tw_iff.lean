-- Prove2me | solution 1 for GlobalTheory.PD.Model.mem_tw_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:55:31.933043+00:00
-- url     : https://prove2.me/submissions/6bd99fa5-030e-41b9-a9de-4e8840bbbf56

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_5a.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFracOfAdjoinEqTop
import Theorems.hex_c1.hex_dd.Thm_GlobalTheory_PD_Model_zpow_mem_of_inv
import Theorems.hex_a2.hex_71.Thm_GlobalTheory_PD_Model_ratio_mem
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.Model
open GlobalTheory.PD
variable (k : Type) [Field k] (d : ℕ)
variable (k : Type) [Field k] {F : Type} [Field F] [Algebra k F] {d : ℕ} (x : Fin (d + 1) → F)
namespace GlobalTheory.PD.Model
theorem _root_.solution (hx : ∀ i, x i ≠ 0) (m : ℤ) {I : Finset (Fin (d + 1))} {i : Fin (d + 1)} (hi : i ∈ I) (f : F) :
    f ∈ tw k x m I ↔ (x 0 / x i) ^ m * f ∈ rA k x I := by
  simp only [tw, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mulLeft_apply, Subalgebra.mem_toSubmodule]
  refine ⟨fun h => h i hi, fun h i' hi' => ?_⟩

  have key : x i / x i' * (x 0 / x i) = x 0 / x i' := by
    rw [div_mul_div_comm, mul_comm (x i) (x 0), mul_div_mul_right _ _ (hx i)]
  have e : (x 0 / x i') ^ m * f = (x i / x i') ^ m * ((x 0 / x i) ^ m * f) := by
    rw [← mul_assoc, ← mul_zpow, key]
  rw [e]
  refine mul_mem (zpow_mem_of_inv k (ratio_mem k x hi' i) ?_ m) h
  rw [inv_div]
  exact ratio_mem k x hi i'
end GlobalTheory.PD.Model
