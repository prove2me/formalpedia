-- Prove2me | solution 1 for UnitaryProducts.Paper.paperFrameOp_eq_series
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:19:47.925154+00:00
-- url     : https://prove2.me/submissions/720d38ca-10b9-4c2f-bb6d-8699c1814501

module
public import Definitions.hex_91.hex_d2.Def_UnitaryProducts_Corrector_PartialFractionMultiplier
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Definitions.hex_b3.hex_4f.Def_UnitaryProducts_Corrector_FrameBounds
public import Definitions.hex_4b.hex_eb.Def_UnitaryProducts_Prose_GeneralSpectralSeries
public import Definitions.hex_5a.hex_ac.Def_UnitaryProducts_Walks_WalkScalarCut
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Theorems.hex_7f.hex_07.Thm_UnitaryProducts_Paper_eigen_interval
public import Theorems.hex_20.hex_1c.Thm_UnitaryProducts_WalkCut_complexFrameMult_ofReal
public import Theorems.hex_39.hex_e8.Thm_UnitaryProducts_frameOp_eq_eigenbasis
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution {Ω : 𝕄} (hΩ : Ω.IsHermitian) {w : ℝ}
    (hw : w < 2 * Real.pi)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) (E : 𝕄) :
    paperFrameOp Ω E = frameOp Ω E := by
  classical
  rw [paperFrameOp, dif_pos hΩ, dif_pos (fun p q ↦ (hwidth p q).trans_lt hw)]
  dsimp only [unitComparisonObjects]
  rw [frameOp_eq_eigenbasis hΩ hw (eigen_interval hΩ hwidth)]
  simp only [UnitStepsProse.complexSpectralMultiplier, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, WalkCut.complexFrameMult_ofReal]
end UnitaryProducts.Paper
