-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatticeFD.exists_measurable_isFundamentalDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:05:24.515286+00:00
-- url     : https://prove2.me/submissions/40a216ed-5b70-40f2-9aee-1b86607dd826

import Mathlib
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_e9.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_SquareIntegrableAtPlace_SqIntAt
import Definitions.hex_a4.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMeasurableIsFundamentalDomain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.FD
open scoped GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatticeFD
namespace GlobalTheory.CompanionTheory.LatticeFD
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (N : ℕ)
    [MeasurableSpace (GA E N)] [BorelSpace (GA E N)] :
    ∃ 𝓕 : Set (GA E N), MeasurableSet 𝓕 ∧ ∀ μ : Measure (GA E N), IsFundamentalDomain (latticeGL E N) 𝓕 μ :=
  ⟨GlobalTheory.AutomorphicL2Unitary.stdDom (latticeGL E N), GlobalTheory.AutomorphicL2Unitary.measurableSet_stdDom _,
    fun μ => GlobalTheory.AutomorphicL2Unitary.isFundamentalDomain_stdDom _ μ⟩
end GlobalTheory.CompanionTheory.LatticeFD
