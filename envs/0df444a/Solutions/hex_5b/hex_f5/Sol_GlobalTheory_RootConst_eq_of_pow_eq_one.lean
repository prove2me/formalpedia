-- Prove2me | solution 1 for GlobalTheory.RootConst.eq_of_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:32:03.846894+00:00
-- url     : https://prove2.me/submissions/762f5532-6eb9-4b2b-8936-f524f51dca9c

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_b3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ContinuousOnThetaFrameValueHolomorphicFamilyStatement
import Definitions.hex_69.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasAlgebraicChartsOfIsStandardSmooth
import Definitions.hex_bb.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsConnectedAndDenseComplHypersurface
import Definitions.hex_bd.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsMvPolynomialOfPolyBoundOffHypersurface
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsConnectedUnramifiedCoverOfIrreducible
import Definitions.hex_31.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsPrimitiveElementDiscriminantMultiple
import Definitions.hex_79.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIsConnectedPrincipalOpen
import Definitions.hex_b8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_PrincipalOpenDenseComplexPoints
import Definitions.hex_1e.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsConnectedBasicOpenComplexPointsOfDense
import Definitions.hex_7a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueEqUnitSmoothConnectedBase
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_continuousOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open GlobalTheory GlobalTheory.RootConst
open GlobalTheory.AffinePoints
namespace GlobalTheory.RootConst
theorem _root_.solution {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {u : X → ℂ}
    (hu : Continuous u) {N : ℕ} (hN : 1 ≤ N) (h : ∀ x, u x ^ N = 1) (x y : X) : u x = u y := by
  have hfin : {z : ℂ | z ^ N = 1}.Finite := by
    refine (Polynomial.nthRootsFinset N (1 : ℂ)).finite_toSet.subset fun z hz => ?_
    exact Finset.mem_coe.2 ((Polynomial.mem_nthRootsFinset hN 1).2 hz)
  exact isPreconnected_univ.constant_of_mapsTo hfin.isDiscrete hu.continuousOn
    (fun z _ => h z) trivial trivial
end GlobalTheory.RootConst
