-- Prove2me | solution 1 for UnitaryProducts.PaperProof.canonical_cell_bound_LM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:41:25.135701+00:00
-- url     : https://prove2.me/submissions/b9aced5c-44db-489b-8949-7c3f23a71ff5

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_be.hex_45.Def_UnitaryProducts_PaperProof_ExponentialDefinitions
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_07.hex_32.Def_UnitaryProducts_PaperProof_CanonicalCell
public import Theorems.hex_b4.hex_0f.Thm_UnitaryProducts_PaperProof_canonical_cell_comparison_assembly
public import Theorems.hex_0e.hex_e9.Thm_UnitaryProducts_PaperProof_lem_boundary_uniform
public import Theorems.hex_47.hex_04.Thm_UnitaryProducts_PaperProof_sum_Icc_one_eq_sum_range
public import Theorems.hex_9e.hex_37.Thm_UnitaryProducts_PaperProof_uniform_residual_integral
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
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] {T : ℕ} (hT : 0 < T)
    (H Hd U V : ℝ → 𝕄) (hH : IsTimeDepHamiltonian H)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    {L M w : ℝ} (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ L)
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Hd t - Hd s‖ ≤ M * |t - s|)
    (hw : w < 2 * π) (hwidth : AllSampleWidth T T H hH w)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (hV : IsEvolution (fun t ↦ H (sample T (t / T))) V 0 T) :
    let c₀ := frameBound w - frameBound (w / 2) / 2
    let c₁ := c₀ / 4 + 1 / 64
    let Yb := fun s ↦ frameOp (H s) (Hd s)
    let sigma := ∑ j ∈ Finset.range T,
      ‖Yb (((j : ℝ) + 1) / T) - Yb ((j : ℝ) / T)‖
    ‖V T - U T‖ ≤ (1 / T : ℝ) * (2 * c₀ * L + M / 24 + c₁ * L ^ 2 + sigma) := by
  intro c₀ c₁ Yb sigma
  have ht : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hb := (lem_boundary_uniform ht hT H Hd hH hd hbd hl hw hwidth).1
  have hr := uniform_residual_integral ht.le hT H Hd hH hd hbd hl hw hwidth
  have hc := canonical_cell_comparison_assembly ht hT H Hd U V hH hU hV _ _ hb hr.1 hr.2.2
  simp only [div_self ht.ne', one_smul, pow_two, div_mul_eq_div_div,
    sum_Icc_one_eq_sum_range, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hc
  exact hc.trans_eq (by dsimp [c₀, c₁, sigma, Yb]; ring)
end UnitaryProducts.PaperProof
