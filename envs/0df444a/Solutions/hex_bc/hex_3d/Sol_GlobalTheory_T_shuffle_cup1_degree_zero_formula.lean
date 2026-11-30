-- Prove2me | solution 1 for GlobalTheory.T.shuffle_cup1_degree_zero_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:51:34.758526+00:00
-- url     : https://prove2.me/submissions/876a4099-08b6-400c-93fc-fb9b710c747b

import Mathlib
import Definitions.hex_8f.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleCup1DegreeZeroFormula
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_fd.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleCup1DegreeZeroFormulaStatement
import Theorems.hex_ad.hex_06.Thm_GlobalTheory_CompanionTheory_HopfC_shuffle_cup1_degree_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R) (u : Cn (box F) 1) (w : Cn (box F) 0), Sh F 0 (cup1 (box F) 0 u w) = bv F OrderHom.id (cst 1 0) u * bv F (cst 0 1) OrderHom.id w := by
  first | exact @GlobalTheory.CompanionTheory.HopfC.shuffle_cup1_degree_zero | exact GlobalTheory.CompanionTheory.HopfC.shuffle_cup1_degree_zero | (intros; apply GlobalTheory.CompanionTheory.HopfC.shuffle_cup1_degree_zero <;> assumption)
end _root_.GlobalTheory.T
