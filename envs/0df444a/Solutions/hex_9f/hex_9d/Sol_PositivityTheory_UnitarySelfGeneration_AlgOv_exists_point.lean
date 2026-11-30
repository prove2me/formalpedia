-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.AlgOv.exists_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:42:07.213251+00:00
-- url     : https://prove2.me/submissions/86828692-b60a-44f8-a09d-0a064eeb54dc

import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_b3.hex_04.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_OAlgoverAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ)
open scoped TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.AlgOv
namespace PositivityTheory.UnitarySelfGeneration.AlgOv
theorem _root_.solution (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [Nontrivial A] :
    Nonempty (A →ₐ[ℂ] ℂ) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  letI := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ m)
  exact ⟨(IsAlgClosed.lift : (A ⧸ m) →ₐ[ℂ] ℂ).comp (Ideal.Quotient.mkₐ ℂ m)⟩
end PositivityTheory.UnitarySelfGeneration.AlgOv
