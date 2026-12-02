-- Prove2me | solution 1 for UnitaryProducts.PaperProof.all_sample_width_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:07:15.937627+00:00
-- url     : https://prove2.me/submissions/00eb459c-02d8-4238-a566-0e72fdd6aeb9

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (H : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H)
    (Δ w T : ℝ) (N : ℕ) (hN : 0 < N)
    (hΔ : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) (p q : Fin d),
      |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ Δ)
    (hT : 0 ≤ T) (hTN : T * Δ ≤ N * w) :
    ∀ j : ℕ, ∀ hjN : j ≤ N, ∀ p q,
      T / N * |(hH _ (walkCubic_sample hjN)).eigenvalues p -
        (hH _ (walkCubic_sample hjN)).eigenvalues q| ≤ w := by
  intro j hjN p q
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [div_mul_eq_mul_div, div_le_iff₀ hn]
  exact (mul_le_mul_of_nonneg_left (hΔ _ (walkCubic_sample hjN) p q) hT).trans
    (by simpa only [mul_comm] using hTN)
end UnitaryProducts.PaperProof
