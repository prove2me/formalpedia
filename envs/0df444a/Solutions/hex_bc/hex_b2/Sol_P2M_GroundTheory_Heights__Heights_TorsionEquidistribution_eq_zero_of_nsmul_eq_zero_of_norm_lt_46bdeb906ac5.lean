-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_eq_zero_of_nsmul_eq_zero_of_norm_lt_46bdeb906ac5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:59:56.152745+00:00
-- url     : https://prove2.me/submissions/82f7eb0f-4c15-4b47-b33f-49e414402ef0

import Mathlib
import Definitions.hex_17.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Statements
import Definitions.hex_e4.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_PTorsionEquidistribution
import Theorems.hex_8d.hex_14.Thm_P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_coe_intCast_eq_zero_401af4ab2d0e
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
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
open MeasureTheory Filter Metric Set Topology
noncomputable section
open GroundTheory.Heights₂.Heights.TorsionEquidistribution
namespace GroundTheory.Heights₂.Heights.TorsionEquidistribution
theorem _root_.solution {m : ℕ} (hm : 0 < m) {y : AddCircle (1 : ℝ)}
    (hy : m • y = 0) (hn : ‖y‖ < 1 / m) : y = 0 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hts : (QuotientAddGroup.mk t : AddCircle (1 : ℝ)) = ((t - round t : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_sub, coe_intCast_eq_zero, sub_zero]
  have hns : ‖((t - round t : ℝ) : AddCircle (1 : ℝ))‖ = |t - round t| := by
    rw [← hts]; exact UnitAddCircle.norm_eq
  rw [hts] at hy hn ⊢
  rw [hns] at hn
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hy
  obtain ⟨k, hk⟩ := hy
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hk' : (k : ℝ) = m * (t - round t) := by simpa using hk
  have habs : |(k : ℝ)| < 1 := by
    rw [hk', abs_mul, abs_of_pos hm']
    calc (m : ℝ) * |t - round t| < m * (1 / m) := mul_lt_mul_of_pos_left hn hm'
      _ = 1 := by field_simp
  have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast habs)
  have hs0 : t - round t = 0 := by
    rw [hk0, Int.cast_zero] at hk'
    rcases mul_eq_zero.1 hk'.symm with h | h
    · exact absurd h hm'.ne'
    · exact h
  rw [hs0]; rfl
end GroundTheory.Heights₂.Heights.TorsionEquidistribution
