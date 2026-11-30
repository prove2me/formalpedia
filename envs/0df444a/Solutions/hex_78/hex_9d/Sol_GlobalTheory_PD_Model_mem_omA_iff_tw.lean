-- Prove2me | solution 1 for GlobalTheory.PD.Model.mem_omA_iff_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:55:00.892283+00:00
-- url     : https://prove2.me/submissions/bdbcf5ac-8879-4410-840f-8d6f5d631873

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_5a.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFracOfAdjoinEqTop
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
namespace GlobalTheory.PD.Model
theorem _root_.solution {k F : Type} [Field k] [Field F] [Algebra k F] {d : ℕ} (x : Fin (d + 1) → F)
    (hx : ∀ i, x i ≠ 0) (I : Finset (Fin (d + 1))) (f : F) :
    f ∈ omA k x I ↔ (∏ j, x 0 / x j) * f ∈ tw k x (-((d : ℤ) + 1)) I := by
  have hprod : ∀ a : F, ∏ j, a / x j = a ^ (d + 1) / ∏ j, x j := by
    intro a
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [omA, tw, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mulLeft_apply, Subalgebra.mem_toSubmodule]
  refine forall₂_congr fun i _ => ?_

  have e : (x 0 / x i) ^ (-((d : ℤ) + 1)) * ((∏ j, x 0 / x j) * f) = (∏ j, x i / x j) * f := by
    rw [hprod, hprod, show (-((d : ℤ) + 1)) = -((d + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow,
      inv_div, ← mul_assoc]
    congr 1
    rw [div_pow, div_mul_div_comm, mul_comm (x 0 ^ (d + 1)) (∏ j, x j), mul_div_mul_right _ _ (pow_ne_zero _ (hx 0))]
  rw [e]
end GlobalTheory.PD.Model
