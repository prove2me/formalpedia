-- Prove2me | solution 1 for GlobalTheory.HTLine.Ratio.log_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:39:35.685572+00:00
-- url     : https://prove2.me/submissions/4b46d2a6-b712-4b48-abc9-4e3ad986e728

import Mathlib
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPRatio
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
import Definitions.hex_92.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineDomainFrameHasDRStatement
import Definitions.hex_57.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityAndPValuationStatement
import Definitions.hex_41.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitTorsOfGenericLevelStatement
import Definitions.hex_7e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentBasisOfSplitTorsionStatement
import Definitions.hex_e0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralFrameResidueStatement
import Definitions.hex_21.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PresentationTangentCombinationStatement
import Definitions.hex_c4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasRatioOfHasDRGalois

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.HTLine
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory GlobalTheory.HTLine GlobalTheory.HTLine.Ratio
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.HTLine.Ratio
theorem _root_.solution {g₁ b₁ a₁ g₀ b₀ a₀ s c : ℝ} (hb₁ : 0 < b₁) (ha₁ : 0 < a₁) (hb₀ : 0 < b₀) (ha₀ : 0 < a₀) (hs : 0 < s)
    (h₁ : g₁ * b₁ = a₁) (h₀ : g₀ * b₀ = a₀) (hc : Real.log s = -c) :
    (Real.log g₁ - c) - (Real.log g₀ - 0) = Real.log (s * a₁ * b₀) - Real.log (b₁ * a₀) := by
  have n₁ : g₁ ≠ 0 := fun e => ha₁.ne' (by rw [← h₁, e, zero_mul])
  have n₀ : g₀ ≠ 0 := fun e => ha₀.ne' (by rw [← h₀, e, zero_mul])
  have e₁ : Real.log g₁ + Real.log b₁ = Real.log a₁ := by rw [← h₁, Real.log_mul n₁ hb₁.ne']
  have e₀ : Real.log g₀ + Real.log b₀ = Real.log a₀ := by rw [← h₀, Real.log_mul n₀ hb₀.ne']
  rw [Real.log_mul (mul_pos hs ha₁).ne' hb₀.ne', Real.log_mul hs.ne' ha₁.ne', Real.log_mul hb₁.ne' ha₀.ne']
  linarith
end GlobalTheory.HTLine.Ratio
