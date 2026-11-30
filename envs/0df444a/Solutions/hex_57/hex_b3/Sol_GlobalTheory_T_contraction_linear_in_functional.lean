-- Prove2me | solution 1 for GlobalTheory.T.contraction_linear_in_functional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:00:14.776209+00:00
-- url     : https://prove2.me/submissions/35b184b2-5dcf-421e-b29d-a5453a4e9136

import Mathlib
import Definitions.hex_be.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLinearInFunctional
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_e4.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLinearInFunctionalStatement
import Theorems.hex_0d.hex_65.Thm_GlobalTheory_CompanionTheory_HopfC_Con_linear_form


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
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R) {p q : ℕ} [Finite (Fin (p + 1) ⥤ C)] (Ξ Ξ' : Cn F p →ₗ[R] R) (r : R) (B : Bi F p q), Con F (Ξ + Ξ') q B = Con F Ξ q B + Con F Ξ' q B ∧ Con F (r • Ξ) q B = r • Con F Ξ q B := by
  first | exact @GlobalTheory.CompanionTheory.HopfC.Con_linear_form | exact GlobalTheory.CompanionTheory.HopfC.Con_linear_form | (intros; apply GlobalTheory.CompanionTheory.HopfC.Con_linear_form <;> assumption)
end _root_.GlobalTheory.T
