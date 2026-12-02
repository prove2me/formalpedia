-- Prove2me | solution 1 for UnitaryProducts.PaperProof.uniform_steps_sigma_LM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:08:23.076152+00:00
-- url     : https://prove2.me/submissions/ab3ab754-187a-42c5-be45-c444765b8a79

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_03.hex_1d.Def_UnitaryProducts_PaperProof_UniformCells
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Theorems.hex_33.hex_69.Thm_UnitaryProducts_PaperProof_uniform_step_sigma_LM
public import Theorems.hex_4c.hex_16.Thm_UnitaryProducts_Corrector_frameBound_nonneg
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_d1.hex_24.Thm_UnitaryProducts_unit_lipschitz_constant_nonneg
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] {T : ℝ} (hT : 0 ≤ T) {N : ℕ}
    (H Hd : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    {L M : ℝ} (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ L)
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Hd t - Hd s‖ ≤ M * |t - s|)
    {w : ℝ} (hw : w < 2 * π) (hwidth : AllSampleWidth T N H hH w) :
    let Yb := fun s ↦ frameOp ((T / N) • H s) (Hd s)
    (∑ j ∈ Finset.Icc 1 N, ‖Yb ((j : ℝ) / N) - Yb (((j : ℝ) - 1) / N)‖) ≤
      frameBound w * M + 2 * frameLip w * (T / N) * L ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using mul_nonneg (frameBound_nonneg (by simpa using hwidth 0 (by simp) 0 0))
      (unit_lipschitz_constant_nonneg hl)
  intro Yb
  let C := frameBound w * M + 2 * frameLip w * (T / N) * L ^ 2
  have hterm (j : ℕ) (hj : j ∈ Finset.Icc 1 N) :
      ‖Yb ((j : ℝ) / N) - Yb (((j : ℝ) - 1) / N)‖ ≤ C / N :=
    uniform_step_sigma_LM hT H Hd hH hd hbd hl hw hwidth j
      (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
  -- There are N jumps, each bounded by C/N, including the two endpoint pairs.
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 N, C / N := Finset.sum_le_sum hterm
    _ = (N : ℝ) * (C / N) := by
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ = C := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')
end UnitaryProducts.PaperProof
