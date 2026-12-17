-- Prove2me | solution 1 for GlobalTheory.T.boundary_distance_smooth_interior
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:49:55.644658+00:00
-- url     : https://prove2.me/submissions/49b0262e-eefa-44d1-aca6-2b333ad025ba

import Mathlib
import Definitions.hex_76.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryDistanceSmoothInterior
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_8f.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryDistanceSmoothInteriorStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_6a.hex_45.Thm_GlobalTheory_BdFamily_contDiffAt_r
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (x : ToroidalCompactificationData s)
    (σ : κ.c.F →+* ℂ) (n : ℕ) (U : Set (V n)) (y : V n → CxPts (genStr s.T.Z) σ), IsOpen U →
    IsHolTo U (fun b => (y b).1) → ContinuousOn y U → ∀ u ∈ U, ¬ LiesIn (y u) (genBd s.T.Z) →
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun v => x.r σ (y v)) u := by
  first | exact @GlobalTheory.BdFamily.contDiffAt_r | exact GlobalTheory.BdFamily.contDiffAt_r | (intros; apply GlobalTheory.BdFamily.contDiffAt_r <;> assumption)
end _root_.GlobalTheory.T
