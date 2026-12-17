-- Prove2me | solution 1 for GlobalTheory.FlagClsLoc.spMap_residue_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:07:42.812595+00:00
-- url     : https://prove2.me/submissions/e3efa3bb-e2b6-4041-bdf8-22c8a7f3bc57

import Mathlib
import Definitions.hex_c3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMat
import Definitions.hex_ce.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagComponentPointLiftValuationRingStatement
import Definitions.hex_dc.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarriedFramesSpecialiseFlagComponentLocalRingStatement
import Definitions.hex_1d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationPointExtensionStatement
import Definitions.hex_c9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuativeCriterionExtensionStatement
import Definitions.hex_69.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationSeparatedProper
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar
open GlobalTheory.FlagCls
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagClsLoc
namespace GlobalTheory.FlagClsLoc
theorem _root_.solution {V : Type} [CommRing V] [IsLocalRing V] (t : Sp (IsLocalRing.ResidueField V)) :
    spMap (IsLocalRing.residue V) t = IsLocalRing.closedPoint V := by
  have ht : t = IsLocalRing.closedPoint (IsLocalRing.ResidueField V) :=
    Subsingleton.elim (α := PrimeSpectrum (IsLocalRing.ResidueField V)) _ _
  subst ht
  exact IsLocalRing.comap_closedPoint (IsLocalRing.residue V)
end GlobalTheory.FlagClsLoc
