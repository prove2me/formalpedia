-- Prove2me | solution 1 for UnitaryProducts.Paper.bounded_path_rescale_width
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:38:45.710158+00:00
-- url     : https://prove2.me/submissions/8ebced0c-5e79-48ee-a78c-df76d3caf475

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_86.hex_f2.Def_UnitaryProducts_Spectral_WidthAndGap
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Theorems.hex_8b.hex_a8.Thm_UnitaryProducts_Paper_rescaled_evolution_steps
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
theorem _root_.solution [NeZero d] {H U : ℝ → 𝕄} {T B : ℝ}
    (hT : 0 < T) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hB : ∀ s ∈ Icc (0 : ℝ) 1, ‖H s‖ ≤ B)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T) :
    ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ max 2 (2 * T * B / π + 1) ∧
      IsEvolution (fun t ↦ (T / N) • H (t / N))
        (fun t ↦ U ((T / N) * t)) 0 N ∧ U ((T / N) * N) = U T ∧
      ∀ j : ℕ, ∀ hj : j ≤ N, ∀ p q,
        (T / N) * |(hH _ (unit_sample_mem_le hj)).eigenvalues p -
          (hH _ (unit_sample_mem_le hj)).eigenvalues q| ≤ π := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  let N := max 2 ⌈2 * T * B / π⌉₊
  have hN : 2 ≤ N := le_max_left _ _
  have hceil := Nat.le_ceil (2 * T * B / π)
  have hcount : (N : ℝ) ≤ max 2 (2 * T * B / π + 1) := by
    dsimp [N]; rw [Nat.cast_max]; exact max_le_max le_rfl (Nat.ceil_lt_add_one (by positivity)).le
  have hTN : T * (2 * B) ≤ (N : ℝ) * π := by
    have hle : 2 * T * B / π ≤ (N : ℝ) := hceil.trans (Nat.cast_le.mpr (le_max_right _ _))
    linarith [(div_le_iff₀ pi_pos).mp hle]
  have hΔ : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) (p q : Fin d),
      |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ 2 * B := by
    intro s hs p q
    have hp := spectrum.norm_le_norm_of_mem ((hH s hs).eigenvalues_mem_spectrum_real p)
    have hq := spectrum.norm_le_norm_of_mem ((hH s hs).eigenvalues_mem_spectrum_real q)
    calc _ ≤ |(hH s hs).eigenvalues p| + |(hH s hs).eigenvalues q| := abs_sub _ _
      _ ≤ 2 * B := by simp only [Real.norm_eq_abs] at hp hq; linarith [hB s hs]
  obtain ⟨he, hend⟩ := rescaled_evolution_steps hT N (by omega) hU
  refine ⟨N, hN, hcount, he, hend, ?_⟩
  intro j hj p q
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  calc
    (T / N) * |(hH _ (unit_sample_mem_le hj)).eigenvalues p -
        (hH _ (unit_sample_mem_le hj)).eigenvalues q|
        ≤ (T / N) * (2 * B) :=
      mul_le_mul_of_nonneg_left (hΔ _ (unit_sample_mem_le hj) p q)
        (div_nonneg hT.le hNpos.le)
    _ = T * (2 * B) / N := div_mul_eq_mul_div _ _ _
    _ ≤ (N : ℝ) * π / N := div_le_div_of_nonneg_right hTN hNpos.le
    _ = π := by field_simp
end UnitaryProducts.Paper
