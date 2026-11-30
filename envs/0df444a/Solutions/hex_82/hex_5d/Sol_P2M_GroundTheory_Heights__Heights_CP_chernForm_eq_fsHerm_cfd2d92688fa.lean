-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CP_chernForm_eq_fsHerm_cfd2d92688fa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:47:50.601801+00:00
-- url     : https://prove2.me/submissions/591b7158-1f6e-4bba-931d-b5f1962bf67a

import Mathlib
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_4d.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyTransition
import Theorems.hex_83.hex_59.Thm_P2M_GroundTheory_Heights__Heights_CP_hpair_liftVec_liftVec_54fb70519dde
import Theorems.hex_42.hex_12.Thm_P2M_GroundTheory_Heights__Heights_CP_hpair_liftVec_chartVec_ce6eacf95711
import Theorems.hex_d8.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_CP_hpair_chartVec_liftVec_67d6943bfd84
import Theorems.hex_1e.hex_91.Thm_P2M_GroundTheory_Heights__Heights_CP_hpair_chartVec_self_2e7dd95d11d2
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_19.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_CP_chernCoeff_apply_d58b00a60436
import Theorems.hex_82.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_one_add_normSqSum_pos_b0879a88371d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped ComplexConjugate Matrix
open Set
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP
namespace GroundTheory.Heights₂.Heights.CP
theorem _root_.solution (i : Fin (N + 1)) (z ξ η : Fin N → ℂ) :
    ∑ a, ∑ b, chernCoeff i z a b * ξ a * conj (η b) =
      fsHerm (chartVec i z) (liftVec i ξ) (liftVec i η) := by
  have hS := one_add_normSqSum_pos z
  have h1 : ∑ a, ∑ b, (1 : Matrix (Fin N) (Fin N) ℂ) a b * ξ a * conj (η b) =
      ∑ a, ξ a * conj (η a) := by
    simp [Matrix.one_apply]
  have h2 : ∑ a, ∑ b, conj (z a) * z b * ξ a * conj (η b) =
      (∑ a, ξ a * conj (z a)) * ∑ b, z b * conj (η b) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hpt : ∀ a b, chernCoeff i z a b * ξ a * conj (η b) =
      ((1 / (2 * Real.pi * (1 + normSqSum z)) : ℝ) : ℂ) *
          ((1 : Matrix (Fin N) (Fin N) ℂ) a b * ξ a * conj (η b)) -
        ((1 / (2 * Real.pi * (1 + normSqSum z)) : ℝ) : ℂ) * (((1 + normSqSum z)⁻¹ : ℝ) : ℂ) *
          (conj (z a) * z b * ξ a * conj (η b)) := by
    intro a b; rw [chernCoeff_apply]; ring
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
  rw [fsHerm, hpair_liftVec_liftVec, hpair_chartVec_self, hpair_liftVec_chartVec,
    hpair_chartVec_liftVec]
  have hS' : (1 + (normSqSum z : ℂ)) ≠ 0 := by exact_mod_cast hS.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
end GroundTheory.Heights₂.Heights.CP
