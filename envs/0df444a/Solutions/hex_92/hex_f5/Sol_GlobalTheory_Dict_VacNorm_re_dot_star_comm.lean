-- Prove2me | solution 1 for GlobalTheory.Dict.VacNorm.re_dot_star_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:58:12.084068+00:00
-- url     : https://prove2.me/submissions/870b90b9-99f0-4b3a-9d9f-57b3aafadd34

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFundamentalDomainMeanNormSqThetaChar
import Definitions.hex_75.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PeriodCoordinateThetaOfSignedHeisenbergVacuumStatement
import Definitions.hex_37.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetHermitianFormAtFramePeriodCoordsOfUnitFrameStatement
import Definitions.hex_6d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplOfSelfDual
import Theorems.hex_89.hex_ac.Thm_GlobalTheory_Dict_VacNorm_re_dot_star
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.VacNorm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ}
namespace GlobalTheory.Dict.VacNorm
theorem _root_.solution {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.IsSymm) (u v : Fin g → ℂ) :
    (u ⬝ᵥ (Y.map fun t : ℝ => (t : ℂ)) *ᵥ star v).re = (v ⬝ᵥ (Y.map fun t : ℝ => (t : ℂ)) *ᵥ star u).re := by
  have h (a b : Fin g → ℝ) : a ⬝ᵥ Y *ᵥ b = b ⬝ᵥ Y *ᵥ a := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hY.eq, dotProduct_comm]
  rw [re_dot_star, re_dot_star, h, h (fun i => (u i).im)]
end GlobalTheory.Dict.VacNorm
