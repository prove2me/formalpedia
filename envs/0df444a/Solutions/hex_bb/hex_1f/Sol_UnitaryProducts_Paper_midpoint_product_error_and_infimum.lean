-- Prove2me | solution 1 for UnitaryProducts.Paper.midpoint_product_error_and_infimum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:35:22.041542+00:00
-- url     : https://prove2.me/submissions/008fb7cf-f396-452f-ac9a-173ef9009b97

module
public import Definitions.hex_bc.hex_e4.Def_UnitaryProducts_Approximation_MidpointError
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
public import Theorems.hex_4d.hex_9a.Thm_UnitaryProducts_Paper_fine_steps_split


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator ENNReal
open Complex Set MeasureTheory
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution {H U : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hreg : IsRegulated H 0 T) (hH : ∀ t ∈ Icc 0 T, (H t).IsHermitian)
    (hU : IsEvolution H U 0 T) :
    let osc := fun (n : ℕ) (t : ℕ → ℝ) ↦
      ∑ j ∈ Finset.range n, ∫ x in t j..t (j+1), ‖H x-H ((t j+t (j+1))/2)‖
    (∀ F : ℝ → ℝ, (∀ x, F (-x) = -F x) →
      ∀ (n : ℕ) (t : ℕ → ℝ), (variationCheckpoints H T n).2.1 t →
      ‖midpointProduct ((levelFunctionData F).2 H) n t-U T‖ ≤
        osc n t+T*⨆ j : Fin n, ‖H ((t j+t (j+1))/2)-
          (levelFunctionData F).1 (H ((t j+t (j+1))/2))‖) ∧
    sInf {x : ℝ | ∃ (n : ℕ) (t : ℕ → ℝ), (variationCheckpoints H T n).2.1 t ∧
      x = osc n t} = 0 :=
  (fine_steps_split hT hreg hH hU).imp_right And.left
end UnitaryProducts.Paper
