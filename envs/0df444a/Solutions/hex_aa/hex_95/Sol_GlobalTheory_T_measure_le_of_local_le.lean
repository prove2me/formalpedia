-- Prove2me | solution 1 for GlobalTheory.T.measure_le_of_local_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:45:10.655021+00:00
-- url     : https://prove2.me/submissions/3b1d6dd6-2998-46c4-8911-83a950afcbde

import Mathlib
import Definitions.hex_c0.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureLeOfLocalLe
import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_a7.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDensityPushforwardIntegral
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubsetPartitionNull
import Definitions.hex_18.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOffClosedSubsetStatement
import Definitions.hex_a0.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureLeOfLocalLeStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_0f.hex_9f.Thm_GlobalTheory_FubCover_le_of_open_cover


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
theorem _root_.solution : ∀ (X : Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] (M M' : Measure X) (S : X → Set X) (W : Set X), (∀ x, IsOpen (S x)) → (∀ x ∈ W, x ∈ S x) → M Wᶜ = 0 → (∀ x ∈ W, ∀ A : Set X, MeasurableSet A → A ⊆ S x → M A ≤ M' A) → M ≤ M' := by
  first | exact @GlobalTheory.FubCover.le_of_open_cover | exact GlobalTheory.FubCover.le_of_open_cover | (intros; apply GlobalTheory.FubCover.le_of_open_cover <;> assumption)
end _root_.GlobalTheory.T
