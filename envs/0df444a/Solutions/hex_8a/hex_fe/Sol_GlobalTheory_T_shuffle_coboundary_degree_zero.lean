-- Prove2me | solution 1 for GlobalTheory.T.shuffle_coboundary_degree_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:07:13.31248+00:00
-- url     : https://prove2.me/submissions/77dfc4e9-93ec-477a-b032-6ba369e183b8

import Mathlib
import Definitions.hex_b5.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleCoboundaryDegreeZero
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_02.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleCoboundaryDegreeZeroStatement
import Theorems.hex_7b.hex_02.Thm_GlobalTheory_CompanionTheory_HopfC_Sh_dn_zero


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
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R) (v : Cn (box F) 0), Sh F 0 (dn (box F) 0 v) = prA F (dl 0) (S0 F 0 v) - prA F (dl 1) (S0 F 0 v) := by
  first | exact @GlobalTheory.CompanionTheory.HopfC.Sh_dn_zero | exact GlobalTheory.CompanionTheory.HopfC.Sh_dn_zero | (intros; apply GlobalTheory.CompanionTheory.HopfC.Sh_dn_zero <;> assumption)
end _root_.GlobalTheory.T
