-- Prove2me | solution 1 for P2M_DirectedMap_Dihomotopy_spv_aux__coed_c950f0240393
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:33:57.861415+00:00
-- url     : https://prove2.me/submissions/b952b753-e3fc-42f3-94b3-5088a561d204

import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
import Theorems.hex_82.hex_8f.Thm_FractionEqualities_one_sub_inverse_of_add_one
import Theorems.hex_5e.hex_fd.Thm_P2M_SplitProperties_AuxEqualities_h__a0146e1123b1
import Theorems.hex_f8.hex_3b.Thm_P2M_SplitProperties_AuxEqualities_h__d78dd5b921d0
import Theorems.hex_3f.hex_30.Thm_P2M_SplitProperties_AuxEqualities_h__d99e40a37761
import Theorems.hex_cd.hex_0a.Thm_div_add_div_same


set_option autoImplicit true
open Set DirectedMap
open scoped unitInterval
noncomputable section
open DirectedMap
open DirectedMap.Dihomotopy
variable {X : dTopCat} {f g : D(I, X)} {X₀ X₁ : Set X}
namespace DirectedMap.Dihomotopy
theorem _root_.solution {t : ℝ} {n i : ℕ} (_ : i < n.succ) (ht : (i : ℝ)/(n.succ : ℝ) ≤ t) :
    (i+1 : ℝ) / (n+2 : ℝ) ≤ (1 - 1/(n+1+1)) * t + (1/(n+1+1)) := by
  have h₀ : 0 ≤ (i : ℝ)/(n.succ : ℝ) := by
    apply div_nonneg
    exact Nat.cast_nonneg i
    exact Nat.cast_nonneg n.succ
  have h₁ : 0 ≤ t := le_trans h₀ ht
  have h₂ : (n.succ : ℝ) > 0 := Nat.cast_pos.mpr (Nat.succ_pos n)
  have h₃ : 0 ≤ (n : ℝ) + 1 := by
    apply le_of_lt
    rw [Nat.cast_succ _] at h₂
    exact h₂

  rw [FractionEqualities.one_sub_inverse_of_add_one (by positivity), mul_comm, mul_div, div_add_div_same]

  apply div_le_div₀
  · linarith [mul_nonneg h₁ h₃]
  · apply add_le_add_left
    calc (i : ℝ)
      _ = ↑i * 1                      := by rw [mul_one]
      _ = ↑i * ((↑n.succ)/(↑n.succ))  := by rw [div_self (ne_of_gt h₂)]
      _ = ↑i/(↑n.succ) * (↑n.succ)    := by ring
      _ ≤ t * (↑n.succ)               := mul_le_mul_of_nonneg_right ht (le_of_lt h₂)
      _ = t * (↑n+1)                  := by rw [Nat.cast_succ]
  · positivity
  · exact le_of_eq (by ring)
end DirectedMap.Dihomotopy
