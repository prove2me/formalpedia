-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.graphMap_intCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:05:54.476015+00:00
-- url     : https://prove2.me/submissions/db7db1ec-7740-41ce-b790-af09043529e9

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_ce.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FibreDimB
import Definitions.hex_d9.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GraphIdealArithmeticVarietyImage
import Theorems.hex_87.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_Giv_graphMap_rename_inlV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution (P : Ideal (MRing ι)) (g : (Σ k, ι₂ k) → MRing ι) (n : ℤ) :
    graphMap P g (C n) = C (Ideal.Quotient.mk P (C n)) := by
  have := graphMap_rename_inlV P g (C n)
  rwa [rename_C] at this
end GlobalTheory.CompanionTheory.Ar.Giv
