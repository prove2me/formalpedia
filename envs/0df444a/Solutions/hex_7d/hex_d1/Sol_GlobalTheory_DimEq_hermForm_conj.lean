-- Prove2me | solution 1 for GlobalTheory.DimEq.hermForm_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:05:54.412746+00:00
-- url     : https://prove2.me/submissions/d5eb1b35-8b2b-4a8b-815d-949828ff726c

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_66.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCountableCharts
import Definitions.hex_18.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformisationsSamePointDifferByIsometryStatement
import Definitions.hex_62.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfCountableHolomorphicImagesCoverStatement
import Definitions.hex_b5.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfInjOnDifferentiableOnComplexStatement
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicMapLiftsLocallyToPeriodFamiliesStatement
import Definitions.hex_db.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothBaseDimEqPeriodSpaceDim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.DimEq
variable {O : Type} [Ring O] {bar : O → O} {g : ℕ}
namespace GlobalTheory.DimEq
theorem _root_.solution (N Hm : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℂ) :
    hermForm (Nᵀ * Hm * Nᴴᵀ) u v = hermForm Hm (N *ᵥ u) (N *ᵥ v) := by
  unfold hermForm
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    Matrix.star_mulVec, Matrix.mulVec_transpose]
end GlobalTheory.DimEq
