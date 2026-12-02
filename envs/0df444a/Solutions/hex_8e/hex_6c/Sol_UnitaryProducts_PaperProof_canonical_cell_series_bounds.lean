-- Prove2me | solution 1 for UnitaryProducts.PaperProof.canonical_cell_series_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:07:07.194851+00:00
-- url     : https://prove2.me/submissions/05000c11-615c-4dbc-84c1-6bc5e4a61fb2

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Definitions.hex_c8.hex_1e.Def_UnitaryProducts_PaperProof_UniformDerivativeSeries
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Theorems.hex_fa.hex_fe.Thm_UnitaryProducts_PaperProof_canonical_cell_curve
public import Theorems.hex_b5.hex_28.Thm_UnitaryProducts_Paper_hasWidth_iff
public import Theorems.hex_af.hex_2d.Thm_UnitaryProducts_Paper_paperFrameMult_deriv_eq_series
public import Theorems.hex_b0.hex_23.Thm_UnitaryProducts_Paper_paperFrameMult_eq_series
public import Theorems.hex_5e.hex_61.Thm_UnitaryProducts_Paper_paperFrameOp_eq_series


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {Ω : ℝ → 𝕄} {w : ℝ}
    (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hΩ : IsTimeDepHamiltonian Ω)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p q,
      |(hΩ s hs).eigenvalues p - (hΩ s hs).eigenvalues q| ≤ w)
    (hcΩ : ContDiffOn ℝ 2 Ω (Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ 1 (fun s ↦ frameOp (Ω s) (derivWithin Ω (Icc (0 : ℝ) 1) s))
      (Icc (0 : ℝ) 1) ∧
    ∀ s ∈ Icc (0 : ℝ) 1,
      (‖derivWithin (fun t ↦ frameOp (Ω t) (derivWithin Ω (Icc (0 : ℝ) 1) t))
        (Icc (0 : ℝ) 1) s‖ ≤
        frameBound w * ‖derivWithin (derivWithin Ω (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) s‖ +
          2 * frameLip w * ‖derivWithin Ω (Icc (0 : ℝ) 1) s‖ ^ 2) ∧
      (‖derivWithin (fun t ↦ frameOp (Ω t) (derivWithin Ω (Icc (0 : ℝ) 1) t))
        (Icc (0 : ℝ) 1) s‖ ≤
        frameBound w * ‖derivWithin (derivWithin Ω (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) s‖ +
          2 * frameLip w * ‖derivWithin (fun t ↦ evol (Ω t) 1) (Icc (0 : ℝ) 1) s‖ *
            ‖derivWithin Ω (Icc (0 : ℝ) 1) s‖ +
          (frameBound w - frameBound 0) * ‖derivWithin Ω (Icc (0 : ℝ) 1) s‖ ^ 2) := by
  let K := Icc (0 : ℝ) 1
  have heq : EqOn (fun s ↦ paperFrameOp (Ω s) (derivWithin Ω K s))
      (fun s ↦ frameOp (Ω s) (derivWithin Ω K s)) K := by
    intro s hs
    exact paperFrameOp_eq_series (hΩ s hs) hw (hwidth s hs) _
  have hpaper := canonical_cell_curve hw0 hw hΩ ((hasWidth_iff hΩ).2 hwidth) hcΩ
  refine ⟨hpaper.1.congr heq.symm, ?_⟩
  intro s hs
  have hb := hpaper.2 s hs
  rw [derivWithin_congr heq (heq hs), paperFrameMult_eq_series hw0 hw,
    paperFrameMult_deriv_eq_series hw0 hw,
    paperFrameMult_eq_series (le_refl 0) (by positivity)] at hb
  exact hb
end UnitaryProducts.PaperProof
