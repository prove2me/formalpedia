-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unit_steps_uncentred
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:12:18.641568+00:00
-- url     : https://prove2.me/submissions/6f5dd407-5717-4f16-8f27-645ea7b2335b

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_be.hex_45.Def_UnitaryProducts_PaperProof_ExponentialDefinitions
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_07.hex_32.Def_UnitaryProducts_PaperProof_CanonicalCell
public import Theorems.hex_b4.hex_0f.Thm_UnitaryProducts_PaperProof_canonical_cell_comparison_assembly
public import Theorems.hex_97.hex_7b.Thm_UnitaryProducts_PaperProof_cor_residual
public import Theorems.hex_47.hex_04.Thm_UnitaryProducts_PaperProof_sum_Icc_one_eq_sum_range
public import Theorems.hex_8b.hex_98.Thm_UnitaryProducts_PaperProof_uniform_boundary_endpoints
public import Theorems.hex_f7.hex_7d.Thm_UnitaryProducts_PaperProof_unitPhysicalResidual_integral
public import Theorems.hex_26.hex_4f.Thm_UnitaryProducts_PaperProof_unit_residual_integral
public import Theorems.hex_4c.hex_7f.Thm_UnitaryProducts_Paper_UnitStepsProse_center_bound_nonneg
public import Theorems.hex_d5.hex_0e.Thm_UnitaryProducts_Paper_norm_le_unitSupNorm
public import Theorems.hex_72.hex_2f.Thm_UnitaryProducts_continuousOn_of_norm_sub_le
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
    ‖V T - U T‖ ≤ (1 / T : ℝ) * (c₀ * (‖Hd 0‖ + ‖Hd 1‖) + M / 24 + c₁ * L ^ 2 + sigma) := by
  intro c₀ c₁ Yb sigma
  have ht : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  -- Start with Theorem 2.2, then supply endpoints, jumps, and the residual moments.
  have hcomparison := canonical_cell_comparison_assembly ht hT H Hd U V hH hU hV
  have hb := uniform_boundary_endpoints ht hT H Hd hH hw hwidth
  have hr := unit_residual_integral hT H Hd hH hd hbd hl hw hwidth
  have hres := cor_residual hT H Hd hH hd hl hw hwidth
  have hsup : unitSupNorm Hd ≤ L :=
    csSup_le ((nonempty_Icc.mpr zero_le_one).image _) (forall_mem_image.mpr hbd)
  have hsup0 : 0 ≤ unitSupNorm Hd := (norm_nonneg (Hd 0)).trans
    (norm_le_unitSupNorm (continuousOn_of_norm_sub_le hl) (by norm_num))
  have hw0 : 0 ≤ w := by simpa using hwidth 0 (by omega) 0 0
  have hc1 : 0 ≤ (frameBound w - frameBound (w / 2) / 2) / 4 + 1 / 64 := by
    have := center_bound_nonneg hw0 hw
    positivity
  have hresL := hres.trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hsup0 hsup 2) hc1)) (by positivity : 0 ≤ (1 / T : ℝ)))
  rw [unitPhysicalResidual_integral hT H Hd hH] at hresL
  have hc := hcomparison _ _ hb hr.1 hresL
  simp only [div_self ht.ne', one_smul, pow_two, div_mul_eq_div_div,
    sum_Icc_one_eq_sum_range, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hc
  exact hc.trans_eq (by dsimp [c₀, c₁, sigma, Yb]; ring)
end UnitaryProducts.PaperProof
