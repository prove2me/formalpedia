-- Prove2me | solution 1 for GlobalTheory.T.polarized_fibre_lie_basis_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T04:47:45.23219+00:00
-- url     : https://prove2.me/submissions/603ce710-1f6b-4750-8788-ace08213afe0

import Mathlib
import Definitions.hex_bc.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedFibreLieBasisLift
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_a4.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedFibreLieBasisLiftStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9c.hex_41.Thm_GlobalTheory_LieHt_exists_isLieBasis_isVecOver_of_isPolFibre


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
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (F : SemiFib K) (K'' : Type) [Field K''] [NumberField K''] [Algebra K K''] (P : Out.PolAV (Sp K'')) (ψ : P.A.left ⟶ F.P₀.A.left), GlobalTheory.IsPolFibre (algebraMap K K'') F.P₀ P ψ → ∃ v' : Fin F.P₀.g → (epsR K'' ⟶ P.A), (∀ k, GlobalTheory.IsVecOver (algebraMap K K'') ψ (F.v k) (v' k)) ∧ IsLieBasis v' := by
  first | exact @GlobalTheory.LieHt.exists_isLieBasis_isVecOver_of_isPolFibre | exact GlobalTheory.LieHt.exists_isLieBasis_isVecOver_of_isPolFibre | (intros; apply GlobalTheory.LieHt.exists_isLieBasis_isVecOver_of_isPolFibre <;> assumption)
end _root_.GlobalTheory.T
