-- Prove2me | solution 1 for UnitaryProducts.PaperProof.frame_series_derivative_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:01:45.119331+00:00
-- url     : https://prove2.me/submissions/5b7be073-5e02-4ba2-b346-1ccc8583209c

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
public import Definitions.hex_c8.hex_1e.Def_UnitaryProducts_PaperProof_UniformDerivativeSeries
public import Theorems.hex_8f.hex_e5.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_hasDerivAt_scalar
public import Theorems.hex_1e.hex_54.Thm_UnitaryProducts_PaperProof_general_series_derivative_bound


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d]
    {Ω D : ℝ → 𝕄} {Ωd Dd : 𝕄} {S : Set ℝ} {s : ℝ}
    (hΩd : HasDerivWithinAt Ω Ωd S s) (hDd : HasDerivWithinAt D Dd S s)
    (hu : UniqueDiffWithinAt ℝ S s) (hΩ : (Ω s).IsHermitian)
    {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) :
    ‖derivWithin (fun t ↦ frameOp (Ω t) (D t)) S s‖ ≤
      frameBound w * ‖Dd‖ + 2 * frameLip w * ‖Ωd‖ * ‖D s‖ := by
  have hb := general_series_derivative_bound frame_nonnegativeSeries
    hΩd hDd hu hΩ hw0 hw hwidth
  rw [(frame_nonnegativeSeries.hasDerivAt_scalar hw0 hw).deriv] at hb
  exact hb
end UnitaryProducts.PaperProof
