-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.exists_mdir_eq_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:41:43.594933+00:00
-- url     : https://prove2.me/submissions/bcdff170-4900-425a-b864-e50e1d4b8b64

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
import Definitions.hex_ca.hex_87.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoGarding
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory SchwartzMap LineDeriv FourierTransform Real
open scoped ContDiff
noncomputable section
variable {n : ℕ}
variable {v : EuclideanSpace ℝ (Fin n) → ℂ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution (α : Fin n → ℕ) :
    ∃ J : Fin (mabs α) → Fin n, ∀ l, mdir α l = ev (J l) := by
  have h : ∀ l, ∃ i, mdir α l = ev i := fun l ↦ by
    have hmem : mdir α l ∈ mdirList α := List.get_mem _ _
    simp only [mdirList, List.mem_flatMap, List.mem_replicate] at hmem
    obtain ⟨i, -, -, hi⟩ := hmem
    exact ⟨i, hi⟩
  choose J hJ using h
  exact ⟨J, hJ⟩
end GroundTheory.Automorphic.Sobolev
