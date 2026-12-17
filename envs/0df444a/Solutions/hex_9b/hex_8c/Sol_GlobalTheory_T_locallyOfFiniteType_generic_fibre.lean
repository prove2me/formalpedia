-- Prove2me | solution 1 for GlobalTheory.T.locallyOfFiniteType_generic_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:36:32.4765+00:00
-- url     : https://prove2.me/submissions/c4ba6ad6-842b-42ec-a246-a77e31465de4

import Mathlib
import Definitions.hex_d2.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyOfFiniteTypeGenericFibre
import Mathlib
import Definitions.hex_74.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapCompSpMap
import Definitions.hex_aa.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyOfFiniteTypeGenericFibreStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f5.hex_49.Thm_GlobalTheory_HorComp_locallyOfFiniteType_generic_fibre_model


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.CovTest GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (part IsDens chernMat emb)
open GlobalTheory.FlagFibre (Low uni)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open ReciprocityTheory.AnForm.M (LocPot FinHolAtlas IsPotential IsSection)
open GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions (IsProjective IsIrreducibleAnalytic IsIrreducibleComponent regularLocus regIntegral normSec absLogNorm boundary rFun poincarePot IsBoundarySetting)
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.Mean4O
open scoped ContDiff ComplexOrder ENNReal Classical
open GlobalTheory.HorComp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ), LocallyOfFiniteType (genStr s.T.Z) := by
  first | exact @GlobalTheory.HorComp.locallyOfFiniteType_generic_fibre_model | exact GlobalTheory.HorComp.locallyOfFiniteType_generic_fibre_model | (intros; apply GlobalTheory.HorComp.locallyOfFiniteType_generic_fibre_model <;> assumption)
end _root_.GlobalTheory.T
