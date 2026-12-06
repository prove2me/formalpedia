-- Prove2me | solution 1 for P2M_RH_PositivityTheory_Rg_BcB_F_Inert_inertPlaceEx_32fa7c9aaa541783
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:19:05.099031+00:00
-- url     : https://prove2.me/submissions/2f486d6b-b87b-4bd4-b4e2-cfd6d707c90f

import Definitions.hex_08.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameInert
import Definitions.hex_65.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_LRSplit
import Definitions.hex_27.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDegreeOnePrimeNotSplitsCompletely
import Definitions.hex_f1.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertFrames_InertB
import Theorems.hex_d8.hex_a3.Thm_PositivityTheory_Rg_BcB_F_Inert_ExistsNonSplitPlace_mem_of_not_isSplitAt
import Theorems.hex_c9.hex_12.Thm_PositivityTheory_Rg_BcB_F_Inert_ExistsNonSplitPlace_exists_not_isSplitAt
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_61.hex_a1.Thm_PositivityTheory_Rg_BcB_F_Rig_eventually_isUnramU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Inert
namespace PositivityTheory.Rg.BcB.F.Inert
theorem _root_.solution : InertPlaceEx := by
  intro E _ _ _ _ n π hπ Sec hS X
  have hfin : {w : Pl E | ¬ IsUnramU π w}.Finite :=
    Filter.eventually_cofinite.1 (PositivityTheory.Rg.BcB.F.Rig.eventually_isUnramU hπ)
  obtain ⟨w, hwB, hw⟩ := ExistsNonSplitPlace.exists_not_isSplitAt ((X : Set (Pl E)) ∪ {w | ¬ IsUnramU π w})
    (X.finite_toSet.union hfin)
  refine ⟨w, ExistsNonSplitPlace.mem_of_not_isSplitAt hS hw, fun h => hwB (Or.inl h), hw, ?_⟩
  by_contra h
  exact hwB (Or.inr h)
end PositivityTheory.Rg.BcB.F.Inert
