-- Prove2me | solution 1 for UnitaryProducts.Paper.angularDistance_eq_min
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:29:31.086011+00:00
-- url     : https://prove2.me/submissions/b71e1bfe-ef2e-40a3-abae-c26bc0398b74

module
public import Definitions.hex_d4.hex_e6.Def_UnitaryProducts_Spectral_BandTransfer
public import Definitions.hex_15.hex_65.Def_UnitaryProducts_Spectral_SampledWidth
public import Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Theorems.hex_1a.hex_fa.Thm_UnitaryProducts_Paper_angularDistance_isLeast
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝔼" => EuclideanSpace ℂ (Fin d)
namespace UnitaryProducts.Paper
theorem _root_.solution {x y : ℝ} (hxy : x ≤ y) (hyx : y - x ≤ 2 * π) :
    angularDistance x y = min (y-x) (2*π-(y-x)) := by
  apply (angularDistance_isLeast x y).unique
  constructor
  · by_cases h : y-x ≤ π
    · refine ⟨0, ?_⟩
      dsimp only
      rw [Int.cast_zero, mul_zero, add_zero, abs_of_nonpos (by linarith),
        min_eq_left (by linarith)]
      ring
    · refine ⟨1, ?_⟩
      dsimp only
      rw [Int.cast_one, mul_one, abs_of_nonneg (by linarith), min_eq_right (by linarith)]
      ring
  · rintro g ⟨k, rfl⟩
    change min (y-x) (2*π-(y-x)) ≤ |x-y+2*π*(k:ℝ)|
    by_cases hk : k ≤ 0
    · have hk' : (k:ℝ) ≤ 0 := by exact_mod_cast hk
      have hb : y-x ≤ -(x-y+2*π*k) := by
        have hm := mul_le_mul_of_nonneg_left hk' Real.two_pi_pos.le
        linarith
      exact (min_le_left _ _).trans (hb.trans (neg_le_abs _))
    · have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      have hb : 2*π-(y-x) ≤ x-y+2*π*k := by
        have hm := mul_le_mul_of_nonneg_left hk' Real.two_pi_pos.le
        linarith
      exact (min_le_right _ _).trans (hb.trans (le_abs_self _))
end UnitaryProducts.Paper
