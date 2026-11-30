-- Prove2me | solution 1 for GlobalTheory.exists_isLieNormSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:01:30.684208+00:00
-- url     : https://prove2.me/submissions/98e5921f-378d-44e8-8c6a-a72287cfcd25

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_62.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ModularJExpansionAndPolynomialAndIsIntegral
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_DedekindZetaEqSumRealEisenstein
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Theorems.hex_d1.hex_92.Thm_GlobalTheory_IsVecOver_isTangent
import Theorems.hex_8e.hex_36.Thm_GlobalTheory_existsUnique_isVecOver
import Theorems.hex_d1.hex_81.Thm_GlobalTheory_exists_isPolFibre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped UpperHalfPlane
open GlobalTheory
variable {R R' : Type} [CommRing R] [CommRing R']
namespace GlobalTheory
theorem _root_.solution (hU : ThetaUnifAV) (hB : Out.PolBaseChangeSt) (P : Out.PolAV (Sp R))
    {v : epsR R ⟶ P.A} (hv : IsTangent v) (s : R →+* ℂ) : ∃ r, IsLieNormSq P v s r := by
  obtain ⟨P', φ, h⟩ := exists_isPolFibre hB s P
  obtain ⟨v', hv', -⟩ := existsUnique_isVecOver h.2.1.1 v
  obtain ⟨rig, hrig⟩ := P'.rigid
  obtain ⟨u, Hm, χ, -, hA, -, hd, -⟩ := hU P' rig hrig
  obtain ⟨w, hw, -⟩ := hd v' (hv'.isTangent h.2.1 hv)
  exact ⟨_, P', φ, v', u, Hm, χ, w, h, hv', hA, hw, rfl⟩
end GlobalTheory
