-- Prove2me | solution 1 for UnitaryProducts.Paper.rounded_hamiltonian_regulated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:18:08.1562+00:00
-- url     : https://prove2.me/submissions/fa02bcc5-f4fe-4ce5-9999-a3e17dea9aa6

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_86.hex_f2.Def_UnitaryProducts_Spectral_WidthAndGap
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Theorems.hex_42.hex_9e.Thm_UnitaryProducts_Paper_piecewise_regulated
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Real Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution (H : ℝ → 𝕄) (N : ℕ) :
    IsRegulated (fun t ↦ H ((⌊t + 1 / 2⌋ : ℝ) / N)) 0 N := by
  let a : ℕ → ℝ := fun j ↦ if j = 0 then 0 else min N ((j : ℝ) - 1 / 2)
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a (N + 1) = N := by
    simp only [a, Nat.add_one_ne_zero, if_false, Nat.cast_add, Nat.cast_one]
    exact min_eq_left (by linarith)
  rw [← ha0, ← haN]
  apply piecewise_regulated _ a (fun j ↦ H ((j : ℝ) / N)) (N + 1)
  intro j hj t ht
  have hjN : (j : ℝ) ≤ N := by exact_mod_cast (show j ≤ N by omega)
  have hlo : (j : ℝ) ≤ t + 1 / 2 := by
    by_cases hz : j = 0
    · subst j; simp only [ha0] at ht; push_cast; linarith [ht.1]
    · have he : a j = (j : ℝ) - 1 / 2 := by
        simp only [a, if_neg hz]; exact min_eq_right (by linarith)
      rw [he] at ht; linarith [ht.1]
  have hhi : t + 1 / 2 < (j : ℝ) + 1 := by
    have he : a (j + 1) ≤ (j : ℝ) + 1 / 2 := by
      simp only [a, Nat.add_one_ne_zero, if_false, Nat.cast_add, Nat.cast_one]
      linarith [min_le_right (N : ℝ) ((j : ℝ) + 1 - 1 / 2)]
    linarith [ht.2]
  have hfloor : ⌊t + 1 / 2⌋ = (j : ℤ) := Int.floor_eq_iff.mpr
    ⟨by simpa only [Int.cast_natCast] using hlo,
      by simpa only [Int.cast_natCast] using hhi⟩
  simp only [hfloor, Int.cast_natCast, haN]
end UnitaryProducts.Paper
