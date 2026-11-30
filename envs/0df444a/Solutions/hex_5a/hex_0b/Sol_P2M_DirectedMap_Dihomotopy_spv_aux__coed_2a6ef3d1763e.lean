-- Prove2me | solution 1 for P2M_DirectedMap_Dihomotopy_spv_aux__coed_2a6ef3d1763e
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:34:00.546308+00:00
-- url     : https://prove2.me/submissions/83622676-bb56-4492-a888-724354c8a7b8

import Definitions.hex_20.hex_65.Def_Lean4_path_cover
import Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
import Theorems.hex_82.hex_8f.Thm_FractionEqualities_one_sub_inverse_of_add_one
import Theorems.hex_5e.hex_fd.Thm_P2M_SplitProperties_AuxEqualities_h__a0146e1123b1
import Theorems.hex_f8.hex_3b.Thm_P2M_SplitProperties_AuxEqualities_h__d78dd5b921d0
import Theorems.hex_cd.hex_0a.Thm_div_add_div_same


set_option autoImplicit true
open Set DirectedMap
open scoped unitInterval
noncomputable section
open DirectedMap
open DirectedMap.Dihomotopy
variable {X : dTopCat} {f g : D(I, X)} {X₀ X₁ : Set X}
namespace DirectedMap.Dihomotopy
theorem _root_.solution {t : ℝ} {n i : ℕ} (_ : i < n.succ) (ht₀ : 0 ≤ t) (ht : t ≤ (i.succ : ℝ)/(n.succ : ℝ)) :
    (1 - 1/(n+1+1 : ℝ)) * t + (1/(n+1+1 : ℝ)) ≤ (i+2 : ℝ) / (n+2 : ℝ) := by
  have h₀ : (n.succ : ℝ) > 0 := Nat.cast_pos.mpr (Nat.succ_pos n)
  have h₁ : (n : ℝ) ≥ 0 := Nat.cast_nonneg n
  have h₂ : (i : ℝ) ≥ 0 := Nat.cast_nonneg i
  rw [FractionEqualities.one_sub_inverse_of_add_one (by positivity), mul_comm, mul_div, div_add_div_same]
  apply div_le_div₀ <;> try linarith
  · rw [←one_add_one_eq_two, ←add_assoc]
    apply add_le_add_left
    calc t * (n + 1 : ℝ)
      _ = t * (↑n.succ)                   := by rw [Nat.cast_succ]
      _ ≤ (↑i.succ)/(↑n.succ) * (↑n.succ) := mul_le_mul_of_nonneg_right ht (le_of_lt h₀)
      _ = (↑n.succ)/(↑n.succ) * (↑i.succ) := by ring
      _ = 1 * (↑i.succ)                   := by rw [div_self (ne_of_gt h₀)]
      _ = (↑i.succ)                       := one_mul _
      _ = (↑i + 1)                        := by rw [Nat.cast_succ]
end DirectedMap.Dihomotopy
