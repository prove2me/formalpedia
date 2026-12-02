-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cell_residual_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:03:02.419156+00:00
-- url     : https://prove2.me/submissions/9fba96d7-b7a1-41fb-b03b-d87ac48948ad

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Definitions.hex_c8.hex_1e.Def_UnitaryProducts_PaperProof_UniformDerivativeSeries
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Theorems.hex_3e.hex_e3.Thm_UnitaryProducts_PaperProof_global_residual_split
public import Theorems.hex_5d.hex_e1.Thm_UnitaryProducts_PaperProof_cell_taylor_remainder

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
theorem _root_.solution {J : Set ℝ} (hJ : J.OrdConnected) (h0 : 0 ∈ J)
    {K Kd : ℝ → 𝕄} {Ω D Y Yd : 𝕄}
    (hd : ∀ s ∈ J, HasDerivWithinAt K (Kd s) J s)
    (hc : ContinuousOn Kd J) (hK : K 0 = Ω) (hKd : Kd 0 = D)
    {τ : ℝ} (hτ : τ ∈ J) :
    K τ - Ω - Yd - I • (K τ * Y - Y * Ω) =
      (τ • D - Yd - I • (Ω * Y - Y * Ω)) +
        (∫ s in (0 : ℝ)..τ, Kd s - D) - I • ((K τ - Ω) * Y) := by
  have hrem := cell_taylor_remainder hJ h0 hd hc hτ
  rw [hK, hKd] at hrem
  rw [global_residual_split, hrem]
end UnitaryProducts.PaperProof
