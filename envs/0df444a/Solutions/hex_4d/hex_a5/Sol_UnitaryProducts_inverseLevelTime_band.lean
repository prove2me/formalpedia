-- Prove2me | solution 1 for UnitaryProducts.inverseLevelTime_band
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:12:47.494483+00:00
-- url     : https://prove2.me/submissions/f738273e-74c2-48e8-a972-ddaf5747f4b8

module
public import Definitions.hex_ea.hex_6b.Def_UnitaryProducts_Approximation_SimulationError
public import Definitions.hex_6a.hex_9c.Def_UnitaryProducts_Evolution_ExplicitSchedule
public import Theorems.hex_50.hex_20.Thm_UnitaryProducts_level_nonempty
public import Theorems.hex_09.hex_af.Thm_UnitaryProducts_level_bdd
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_9a.hex_72.Thm_UnitaryProducts_inverseLevelTime_mem
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.inverseLevelTime_last

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {φ : ℝ → ℝ} {T : ℝ} {n j : ℕ}
    (hT : 0 ≤ T) (hφ : MonotoneOn φ (Icc 0 T)) (hj : j < n)
    {x y : ℝ} (hx : inverseLevelTime φ T n j < x) (hxy : x ≤ y)
    (hy : y < inverseLevelTime φ T n (j + 1)) :
    (j : ℝ) * (φ T - φ 0) / n ≤ φ x - φ 0 ∧ φ x - φ 0 ≤ φ y - φ 0 ∧
      φ y - φ 0 ≤ ((j : ℝ) + 1) * (φ T - φ 0) / n := by
  have hn : 0 < n := Nat.zero_lt_of_lt hj
  have hℓ : 0 ≤ φ T - φ 0 := sub_nonneg.mpr (hφ ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT)
  have hxI : x ∈ Icc 0 T := ⟨(inverseLevelTime_mem hT hℓ j).1.trans hx.le,
    hxy.trans (hy.le.trans (inverseLevelTime_mem hT hℓ (j + 1)).2)⟩
  have hyI : y ∈ Icc 0 T := ⟨hxI.1.trans hxy,
    hy.le.trans (inverseLevelTime_mem hT hℓ (j + 1)).2⟩
  refine ⟨?_, sub_le_sub_right (hφ hxI hyI hxy) _, ?_⟩
  · by_cases hj0 : j = 0
    · simp only [hj0, Nat.cast_zero, zero_mul, zero_div]
      exact sub_nonneg.mpr (hφ ⟨le_rfl, hT⟩ hxI hxI.1)
    · rw [inverseLevelTime, if_neg hj0, if_neg (not_le.mpr hj)] at hx
      obtain ⟨z, hz, hzx⟩ := exists_lt_of_csInf_lt (level_nonempty hT hℓ hj.le) hx
      exact hz.2.trans (sub_le_sub_right (hφ hz.1 hxI hzx.le) _)
  · by_cases hjn : j + 1 = n
    · rw [← Nat.cast_add_one, hjn, mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne')]
      exact sub_le_sub_right (hφ hyI ⟨hT, le_rfl⟩ hyI.2) _
    · have hnot : ¬ ((j + 1 : ℕ) : ℝ) * (φ T - φ 0) / n ≤ φ y - φ 0 := fun h ↦ by
        rw [inverseLevelTime, if_neg (by omega), if_neg (by omega)] at hy
        exact (not_le.mpr hy) (csInf_le (level_bdd φ T n (j + 1)) ⟨hyI, h⟩)
      simpa only [Nat.cast_add_one] using (lt_of_not_ge hnot).le
end UnitaryProducts
