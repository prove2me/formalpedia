-- Prove2me | solution 1 for GlobalTheory.T.tangent_linear_combination_isTangent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T08:14:12.528302+00:00
-- url     : https://prove2.me/submissions/c6b92743-bc17-44f4-b006-2e94a0995c46

import Mathlib
import Definitions.hex_94.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentLinearCombinationIsTangent
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_a5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentLinearCombinationIsTangentStatement
import Theorems.hex_1b.hex_b0.Thm_GlobalTheory_SecJet_isTangent_tanComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] (m : ℕ) (v : Fin m → (epsR R ⟶ G)) (c : Fin m → R), (∀ i, IsTangent (v i)) → IsTangent (tanComb c v) := by
  first | exact @GlobalTheory.SecJet.isTangent_tanComb | exact GlobalTheory.SecJet.isTangent_tanComb | (intros; apply GlobalTheory.SecJet.isTangent_tanComb <;> assumption)
end _root_.GlobalTheory.T
