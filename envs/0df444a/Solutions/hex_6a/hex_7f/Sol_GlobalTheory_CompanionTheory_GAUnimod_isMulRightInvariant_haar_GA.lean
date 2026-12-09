-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GAUnimod.isMulRightInvariant_haar_GA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T18:42:39.534483+00:00
-- url     : https://prove2.me/submissions/f082f551-9666-4da3-a750-550067d46381

import Mathlib
import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_d5.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UfamConst
import Definitions.hex_44.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFundamentalDomainRangeProdMap
import Definitions.hex_a2.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarRightInvariantTotallyComplex
import Theorems.hex_24.hex_53.Thm_GlobalTheory_CompanionTheory_PairDom_isMulRightInvariant_GA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ENNReal
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.CompanionTheory.Conc
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GAUnimod
namespace GlobalTheory.CompanionTheory.GAUnimod
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (N : ℕ) [MeasurableSpace (GA E N)] [BorelSpace (GA E N)] (μ : Measure (GA E N)) [μ.IsHaarMeasure], μ.IsMulRightInvariant :=
  fun E _ _ _ N _ _ μ _ => GlobalTheory.CompanionTheory.PairDom.isMulRightInvariant_GA E N μ
end GlobalTheory.CompanionTheory.GAUnimod
