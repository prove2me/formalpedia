-- Prove2me | solution 1 for UnitaryProducts.PaperProof.contDiffOn_frameOp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:58:26.505618+00:00
-- url     : https://prove2.me/submissions/ab3cf715-9eb5-43d1-835f-b8b50a4be839

module
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
public import Theorems.hex_00.hex_f4.Thm_UnitaryProducts_PaperProof_general_series_contDiffOn


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology BigOperators
open Complex Real Set Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] {Ω D : ℝ → 𝕄} {S : Set ℝ} {w : ℝ}
    (hw : w < 2 * π) (hΩ : ∀ s ∈ S, (Ω s).IsHermitian)
    (hwidth : ∀ s (hs : s ∈ S), ∀ p q,
      |(hΩ s hs).eigenvalues p - (hΩ s hs).eigenvalues q| ≤ w)
    (hcΩ : ContDiffOn ℝ 1 Ω S) (hcD : ContDiffOn ℝ 1 D S) :
    ContDiffOn ℝ 1 (fun s ↦ frameOp (Ω s) (D s)) S := by
  exact general_series_contDiffOn frame_nonnegativeSeries hw hΩ hwidth hcΩ hcD
end UnitaryProducts.PaperProof
