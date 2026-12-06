-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.baseChangeIsobaric_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:59:55.703914+00:00
-- url     : https://prove2.me/submissions/dcdfe5bb-8259-4520-8d5d-559d62ceeb6a

import Mathlib
import Definitions.hex_69.hex_df.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_AtPlace
import Definitions.hex_29.hex_10.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_SplitS
import Definitions.hex_6c.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_LocalL
import Definitions.hex_fd.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_InertR
import Definitions.hex_7f.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_SplitSph
import Definitions.hex_51.hex_47.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_UnramB
import Definitions.hex_df.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_BaseChangeIsobaricOf
import Theorems.hex_7e.hex_84.Thm_PositivityTheory_Rg_BcB_core_of
import Theorems.hex_e0.hex_5b.Thm_Formalism_MainNotions_ChainTied_core_of
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_6e.hex_c0.Thm_GlobalTheory_PfBCI_inert_of_not_unram
import Theorems.hex_22.hex_29.Thm_GlobalTheory_PfBCI_local_subquotient
import Theorems.hex_00.hex_15.Thm_GlobalTheory_PfBCI_split_component
import Theorems.hex_fc.hex_cd.Thm_GlobalTheory_PfBCI_split_spherical
import Theorems.hex_a4.hex_8b.Thm_GlobalTheory_PfBCI_unram_component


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
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open GlobalTheory.PfBCI
namespace PositivityTheory.Rg.BcB
theorem _root_.solution (hS : RunSplit) (hI : RunInert) (hR : Rigid) : GlobalTheory.Published.BaseChangeIsobaric := by
  intro E _ _ _ hE n hn π hπ
  obtain ⟨D, hwt, hS', hU⟩ := core_of hS hI hR hE hn π hπ
  have hex : ∀ w, ∃ P, AtPlace π D.h D.σ w P := by
    intro w
    by_cases hs : IsSplitAt w
    · obtain ⟨P, hsub, hc⟩ := hS' w hs
      exact ⟨P, split_component D.h D.σ hs P hsub (split_spherical hπ hs P hc) hc⟩
    by_cases hu : IsUnramU π w
    · obtain ⟨B, hB, hsum⟩ := hU w hu hs
      obtain ⟨P, hsub, hsph, hsat⟩ := unram_component D.h w (D.σ · w) B hB
      refine ⟨P, hsub, fun _ => hsph, fun s' ϖ q hc hinv α hα => ?_, fun h' => absurd h' hs⟩
      rw [← hsum s' ϖ q hc hinv α hα]
      exact hsat
    · obtain ⟨P, hP'⟩ := local_subquotient D.h w (D.σ · w)
      exact ⟨P, hP', fun h' => absurd h' hu, inert_of_not_unram hu P, fun h' => absurd h' hs⟩
  choose P hPw using hex
  exact ⟨D.c, D.N, D.h, D.V, D.σ, D.m, P, D.pos, D.discrete, D.csd, D.loc, D.inf, fun w => (hPw w).1,
    fun w => (hPw w).2.1, fun w => (hPw w).2.2.1, fun w => (hPw w).2.2.2, hwt⟩
end PositivityTheory.Rg.BcB
