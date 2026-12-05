-- Prove2me | solution 1 for GlobalTheory.NoFixOne.act_Yv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:17:42.495695+00:00
-- url     : https://prove2.me/submissions/e2e02d96-df8d-45b3-ab8c-eed8dcdd2e5d

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_73.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionVanishing
import Theorems.hex_ed.hex_f1.Thm_GlobalTheory_NoFixOne_Yv_eq
import Theorems.hex_35.hex_34.Thm_GlobalTheory_NoFixOne_act_Eab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.NoFixOne
open MvPolynomial Formalism.BasicNotions.TH
variable {P Q R S : ℕ}
theorem solution (v u : Fin Q → ℂ) (g : Pol P Q R S) :
    fockAct1 P Q R S (Yv v u) g =
      (∑ x : Fin S, (∑ a, v a • X (Sum.inr a, Sum.inr x)) * ∑ b, u b • pderiv (Sum.inr b, Sum.inr x) g)
      - (∑ x : Fin R, (∑ b, u b • X (Sum.inr b, Sum.inl x)) * ∑ a, v a • pderiv (Sum.inr a, Sum.inl x) g)
      + ((((S : ℂ) - R) / 2) * ∑ a, v a * u a) • g := by
  rw [Yv_eq]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, act_Eab, smul_add, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 1
  · congr 1
    · simp only [Finset.smul_sum, Finset.sum_mul_sum]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin S)))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin S)))]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => ?_
      rw [smul_mul_smul_comm]
    · simp only [Finset.smul_sum, Finset.sum_mul_sum]
      rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin R)))]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin R)))]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
      rw [smul_mul_smul_comm, mul_comm (u b)]
  · rw [Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp only [if_true, smul_smul]; congr 1; ring
    · intro b _ hb; simp [Ne.symm hb]
    · simp
