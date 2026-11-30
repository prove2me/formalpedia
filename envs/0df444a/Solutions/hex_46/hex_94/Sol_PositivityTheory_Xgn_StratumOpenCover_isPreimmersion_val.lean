-- Prove2me | solution 1 for PositivityTheory.Xgn.StratumOpenCover.isPreimmersion_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:40:54.521216+00:00
-- url     : https://prove2.me/submissions/9210c784-97ed-409f-84e1-7774e28407a7

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_65.hex_31.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsPreimmersionToNormalization
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open scoped CategoryTheory.Obj
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.StratumOpenCover
namespace PositivityTheory.Xgn.StratumOpenCover
theorem _root_.solution (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
    (L : Type) [Field L] [Algebra A L] [Algebra.IsAlgebraic A L]
    (hinj : Function.Injective (algebraMap A L)) (e : L ≃ₐ[A] B) :
    IsPreimmersion (Spec.map (CommRingCat.ofHom (integralClosure A B).val.toRingHom)) := by
  have hB : IsField B := MulEquiv.isField (Field.toIsField L) e.symm.toMulEquiv
  let : Field B := hB.toField
  have : Algebra.IsAlgebraic A B := e.isAlgebraic
  have : IsFractionRing (integralClosure A B) B :=
    integralClosure.isFractionRing_of_algebraic (A := A) (L := B) fun x hx => by
      apply hinj
      apply e.injective
      simpa using hx
  exact IsPreimmersion.of_isLocalization (R := integralClosure A B) (S := B) (nonZeroDivisors _)
end PositivityTheory.Xgn.StratumOpenCover
