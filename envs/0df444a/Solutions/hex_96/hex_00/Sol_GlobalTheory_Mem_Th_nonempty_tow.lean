-- Prove2me | solution 1 for GlobalTheory.Mem.Th.nonempty_tow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:57:09.697481+00:00
-- url     : https://prove2.me/submissions/8f35581f-b4ac-4184-9753-ba5089e979ac

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_21.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_OmegaUpDownForms
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemberDatumOfFlagTie
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqNegOfCommute
import Definitions.hex_4a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSubmoduleThetaFunctions
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsFundamentalDomainOfHaar
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_05.hex_9d.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NotHasInfExpThird
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsInfFamFamily
import Definitions.hex_5d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagSingleSingle
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Theorems.hex_7c.hex_11.Thm_GlobalTheory_Mem_Th_exists_towerSpaces
import Theorems.hex_e9.hex_d4.Thm_GlobalTheory_VolHeckeCheck_isWittLower_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Th
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.Mem.Th
theorem _root_.solution (h : WittLowEx D) : Nonempty (Tow D) := by
  choose X Y i i' hXr hXs hYr hYs hYv hi hi' hrec using exists_towerSpaces D
  have hL : ∀ t j n, ∃ V' : HSp D, (n = 0 → V' = Y t j) ∧
      ((∃ C : Matrix (Fin (Y t j).rank) (Fin n) D.host.E, IsIsoSub (Y t j) C) → IsWittLower (Y t j) V' n ∧ V'.SigOK) := by
    intro t j n
    by_cases hn : n = 0
    · subst hn
      exact ⟨Y t j, fun _ => rfl, fun _ => ⟨GlobalTheory.VolHeckeCheck.isWittLower_self D _, hYs t j⟩⟩
    · by_cases hC : ∃ C : Matrix (Fin (Y t j).rank) (Fin n) D.host.E, IsIsoSub (Y t j) C
      · obtain ⟨V', hV'⟩ := h _ n hC
        exact ⟨V', fun e => absurd e hn, fun _ => hV'⟩
      · exact ⟨Y t j, fun _ => rfl, fun e => absurd e hC⟩
  choose L h0 hL using hL
  exact ⟨{
    Xs := X, Xs_rank := hXr, Xs_sig := hXs, Ys := Y, Ys_rank := hYr
    Ys_sig := fun t j hj => ⟨hYs t j, hYv t j hj⟩
    iXYs := i, iXYs_isom := hi, iYXm := i', iYXm_isom := hi', YsLow := L
    YsLow_zero := fun t j => h0 t j 0 rfl
    YsLow_witt := hL
    Xs_rec := fun j _ => (hrec _ rfl).1 j
    Ys_rec := fun j _ => (hrec _ rfl).2.1 j
    iXYs_rec := fun j _ => (hrec _ rfl).2.2.1 j
    iYXm_rec := (hrec _ rfl).2.2.2 }⟩
end GlobalTheory.Mem.Th
