-- Prove2me | solution 1 for GlobalTheory.T.cup_product_respects_hodge_filtration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:03:03.361556+00:00
-- url     : https://prove2.me/submissions/c04cb17d-c192-4515-bf62-bed57530daef

import Mathlib
import Definitions.hex_d5.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupProductRespectsHodgeFiltration
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_ba.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupProductRespectsHodgeFiltrationStatement
import Theorems.hex_d1.hex_1a.Thm_GlobalTheory_CompanionTheory_CupdR_cup_bilinear_filtered


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K : Type} [CommRing K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (i j : ℕ),
    (∃ b : HdR q i →ₗ[K] HdR q j →ₗ[K] HdR q (i + j), ∀ x y, b x y = cupK q rfl x y) ∧
    ∀ r s, ∀ x ∈ FilR q i r, ∀ y ∈ FilR q j s, cupK q rfl x y ∈ FilR q (i + j) (r + s) := by
  first | exact @GlobalTheory.CompanionTheory.CupdR.cup_bilinear_filtered | exact GlobalTheory.CompanionTheory.CupdR.cup_bilinear_filtered | (intros; apply GlobalTheory.CompanionTheory.CupdR.cup_bilinear_filtered <;> assumption)
end _root_.GlobalTheory.T
