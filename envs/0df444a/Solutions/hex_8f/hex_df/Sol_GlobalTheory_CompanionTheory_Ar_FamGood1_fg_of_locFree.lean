-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FamGood1.fg_of_locFree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:50:56.736453+00:00
-- url     : https://prove2.me/submissions/13f14cec-0671-4514-be1b-18205e114f5b

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_07.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFlattenMany
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Definitions.hex_49.hex_fd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XChartNoethFrac
import Definitions.hex_d7.hex_87.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelFacts
import Theorems.hex_93.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_FamGood1_span_le
import Theorems.hex_c8.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeBC_mem_spanOver_of_mem
import Theorems.hex_62.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeBC_smul_mem_spanOver
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_a8.hex_87.Thm_PositivityTheory_Xgn_A_summand_of_quot_exists_dual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FamGood1
open GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω)
  {E E' : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E']
namespace GlobalTheory.CompanionTheory.Ar.FamGood1
theorem _root_.solution {r : ℕ} {L : AddSubgroup E} (h : LocFree R r L) :
    ∃ S : Finset E, L = spanOver R (S : Set E) ∧ Submodule.span Ω (S : Set E) = ⊤ := by
  classical
  obtain ⟨-, k, φ, v, hv, hφ, hs⟩ := PositivityTheory.Xgn.A_summand_of_quot.exists_dual R h
  refine ⟨Finset.univ.image v, le_antisymm (fun e he => ?_) (span_le R h.1 ?_), ?_⟩
  · rw [← hs e]
    exact sum_mem fun i _ => smul_mem_spanOver R _ (hφ i e he) (mem_spanOver_of_mem R (by simp))
  · intro e he
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at he
    obtain ⟨i, rfl⟩ := he
    exact hv i
  · rw [eq_top_iff]
    intro e _
    rw [← hs e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
end GlobalTheory.CompanionTheory.Ar.FamGood1
