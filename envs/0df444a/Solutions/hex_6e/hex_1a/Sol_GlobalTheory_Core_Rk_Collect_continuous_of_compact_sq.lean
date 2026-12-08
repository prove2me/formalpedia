-- Prove2me | solution 1 for GlobalTheory.Core.Rk.Collect.continuous_of_compact_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:27:46.935687+00:00
-- url     : https://prove2.me/submissions/c5a9c07c-6618-4d09-ab77-5d744a066cff

import Mathlib
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PrinInf
import Definitions.hex_c0.hex_60.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsThetaFam
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_1c.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DefiniteUnitaryQuotientCompactFundamentalDomainStatement
import Definitions.hex_07.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KFiniteTranslatesFiniteDimensionalStatement
import Definitions.hex_7a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLocalPlaceLocalModelsLinearSubspace
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_42.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKernelExistsForContinuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec)
open GlobalTheory.Mem.Th (CptF)
open GlobalTheory.Core.Rk.IP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.Exh GlobalTheory.RegSW
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.Collect
variable {D : D7}
namespace GlobalTheory.Core.Rk.Collect
theorem _root_.solution {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [TopologicalSpace Y]
    (G : X × X → Y) (h : ∀ K : Set X, IsCompact K → ContinuousOn G (K ×ˢ K)) : Continuous G := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨N₁, hc₁, hN₁⟩ := exists_compact_mem_nhds x.1
  obtain ⟨N₂, hc₂, hN₂⟩ := exists_compact_mem_nhds x.2
  exact (h _ (hc₁.union hc₂)).continuousAt
    (prod_mem_nhds (Filter.mem_of_superset hN₁ Set.subset_union_left)
      (Filter.mem_of_superset hN₂ Set.subset_union_right))
end GlobalTheory.Core.Rk.Collect
