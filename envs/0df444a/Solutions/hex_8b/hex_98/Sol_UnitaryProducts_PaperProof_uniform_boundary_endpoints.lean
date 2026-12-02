-- Prove2me | solution 1 for UnitaryProducts.PaperProof.uniform_boundary_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:07:30.223364+00:00
-- url     : https://prove2.me/submissions/23e41dc2-5cc0-4a3c-bc51-8f9d896a62aa

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_03.hex_1d.Def_UnitaryProducts_PaperProof_UniformCells
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Theorems.hex_af.hex_35.Thm_UnitaryProducts_PaperProof_allSampleCorrectorFamily_center_norm_le
public import Theorems.hex_fc.hex_9f.Thm_UnitaryProducts_PaperProof_uniformCorrectionPiece_jump_frame
public import Theorems.hex_4c.hex_7f.Thm_UnitaryProducts_Paper_UnitStepsProse_center_bound_nonneg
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
theorem _root_.solution [NeZero d] {T : ℝ} (hT : 0 < T) {N : ℕ}
    (hN : 0 < N) (H Hd : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H)
    {w : ℝ} (hw : w < 2 * π) (hwidth : AllSampleWidth T N H hH w) :
    let Yr := allSampleCorrectorFamily T N H Hd hH
    let Δ := fun j : ℕ ↦ Yr j (-(1 / 2)) - Yr (j - 1) (1 / 2)
    let Yb := fun s ↦ frameOp ((T / N) • H s) (Hd s)
    let sigma := ∑ j ∈ Finset.Icc 1 N, ‖Yb ((j : ℝ) / N) - Yb (((j : ℝ) - 1) / N)‖
    let c₀ := frameBound w - frameBound (w / 2) / 2
    ‖Yr 0 0‖ + ‖Yr N 0‖ + ∑ j ∈ Finset.Icc 1 N, ‖Δ j‖ ≤
      T / (N : ℝ) ^ 2 * (c₀ * (‖Hd 0‖ + ‖Hd 1‖) + sigma) := by
  intro Yr Δ Yb sigma c₀
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  -- Taking equal eigenvalue indices in the width hypothesis gives 0 ≤ w.
  have hw₀ : 0 ≤ w := by simpa using hwidth 0 (by omega) 0 0
  have hc₀ : 0 ≤ c₀ := center_bound_nonneg hw₀ hw
  -- the proof of Lemma A.1 at the cell centers bounds the two outer endpoint values.
  have hends : ‖Yr 0 0‖ + ‖Yr N 0‖ ≤
      c₀ * T / (N : ℝ) ^ 2 * (‖Hd 0‖ + ‖Hd 1‖) := by
    simpa only [Int.cast_zero, zero_div, Int.cast_natCast, div_self hn.ne', mul_add] using
      add_le_add (allSampleCorrectorFamily_center_norm_le hT.le N H Hd hH hw hwidth
        (r := 0) (by omega)) (allSampleCorrectorFamily_center_norm_le hT.le N H Hd hH hw hwidth
        (r := N) (by omega))
  -- Linearity identifies each jump with T/N² times the adjacent frame-value change.
  have hjump : (∑ j ∈ Finset.Icc 1 N, ‖Δ j‖) = T / (N : ℝ) ^ 2 * sigma := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show Δ j = _ from uniformCorrectionPiece_jump_frame T N H Hd hH hw hwidth
      (j := (j : ℤ)) (by exact_mod_cast (Finset.mem_Icc.mp hj).1)
      (by exact_mod_cast (Finset.mem_Icc.mp hj).2)]
    simp only [norm_smul_of_nonneg (by positivity : 0 ≤ T / (N : ℝ)^2), Yb, Int.cast_natCast]
  rw [hjump]
  exact (add_le_add_left hends (T / (N : ℝ) ^ 2 * sigma)).trans_eq (by ring)
end UnitaryProducts.PaperProof
