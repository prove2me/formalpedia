-- Prove2me | solution 1 for UnitaryProducts.PaperProof.canonical_cell_residual
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:04:57.954797+00:00
-- url     : https://prove2.me/submissions/bc1d3f61-b5e6-4872-95f5-4d1980c2f34e

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Definitions.hex_c8.hex_1e.Def_UnitaryProducts_PaperProof_UniformDerivativeSeries
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Theorems.hex_c7.hex_e0.Thm_UnitaryProducts_PaperProof_cell_corrected_residual
public import Theorems.hex_b3.hex_ad.Thm_UnitaryProducts_Paper_UnitStepsProse_hasDerivAt_periodic_corrector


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
theorem _root_.solution {Ω : 𝕄} (hΩ : Ω.IsHermitian) (D : 𝕄)
    (J : Set ℝ) (hJ : J.OrdConnected) (h0 : 0 ∈ J)
    (K Kd : ℝ → 𝕄)
    (hd : ∀ s ∈ J, HasDerivWithinAt K (Kd s) J s) (hc : ContinuousOn Kd J)
    (hK0 : K 0 = Ω) (hKd0 : Kd 0 = D) {τ : ℝ} (hτ : τ ∈ J) :
    let Y := (periodicCorrectorData Ω hΩ D).2.2
    K τ - Ω - deriv Y τ - I • (K τ * Y τ - Y τ * Ω) =
      (∫ s in (0 : ℝ)..τ, Kd s - D) - I • ((K τ - Ω) * Y τ) := by
  exact cell_corrected_residual hJ h0 hd hc hK0 hKd0 hτ
    (hasDerivAt_periodic_corrector Ω hΩ D τ)
end UnitaryProducts.PaperProof
