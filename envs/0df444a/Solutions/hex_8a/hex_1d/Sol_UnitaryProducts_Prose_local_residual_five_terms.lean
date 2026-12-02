-- Prove2me | solution 1 for UnitaryProducts.Prose.local_residual_five_terms
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:08:01.916909+00:00
-- url     : https://prove2.me/submissions/d6527fe4-baff-4350-a3b9-e73be8cc763e

module
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_ac.hex_98.Def_UnitaryProducts_Prose_WalkComparisonJRS
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
public import Theorems.hex_df.hex_7f.Thm_UnitaryProducts_Prose_local_residual_at_sample


set_option autoImplicit true
@[expose] public section
public section
open Complex Real Set MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {K Kd : ℝ → 𝕄} {τ : ℝ} (Y Yd : 𝕄)
    (hd : ∀ s ∈ uIcc (0 : ℝ) τ, HasDerivAt K (Kd s) s)
    (hi : IntervalIntegrable Kd volume 0 τ) :
    K τ - K 0 - Yd - I • (K τ * Y - Y * K 0) =
      τ • Kd 0 - Yd - I • (K 0 * Y - Y * K 0) +
        (∫ s in (0 : ℝ)..τ, Kd s - Kd 0) - I • ((K τ - K 0) * Y) := by
  rw [local_residual_at_sample,
    intervalIntegral.integral_sub hi intervalIntegrable_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,
    intervalIntegral.integral_const, sub_zero]
  abel
end UnitaryProducts.Prose
