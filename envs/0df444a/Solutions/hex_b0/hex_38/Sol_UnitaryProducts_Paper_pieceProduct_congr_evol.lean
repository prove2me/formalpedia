-- Prove2me | solution 1 for UnitaryProducts.Paper.pieceProduct_congr_evol
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:26:15.560392+00:00
-- url     : https://prove2.me/submissions/d7e99109-79cf-44df-a70c-3b53b1bfc25e

module
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal Pointwise
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.Paper
theorem _root_.solution {τ τ' : ℕ → ℝ} {G G' : ℕ → 𝕄}
    (h : ∀ j, UnitaryProducts.evol (G j) (τ j) = UnitaryProducts.evol (G' j) (τ' j)) (n : ℕ) :
    UnitaryProducts.pieceProduct τ G n = UnitaryProducts.pieceProduct τ' G' n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [UnitaryProducts.pieceProduct, h n, ih]
end UnitaryProducts.Paper
