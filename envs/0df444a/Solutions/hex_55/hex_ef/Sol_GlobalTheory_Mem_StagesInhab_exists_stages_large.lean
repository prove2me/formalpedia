-- Prove2me | solution 1 for GlobalTheory.Mem.StagesInhab.exists_stages_large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:43:19.743594+00:00
-- url     : https://prove2.me/submissions/a30c0e9d-21ca-41b4-8bc0-74d9b1993cc7

import Mathlib
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_e2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColsRowsRestPos
import Definitions.hex_22.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeEmbeddingMemUnitGroup
import Definitions.hex_f6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InhabitedStage
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_4c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocStageInhabited
import Definitions.hex_44.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInnerProductSpace
import Definitions.hex_e4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugateEmbApply
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatBoundPre
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Theorems.hex_53.hex_53.Thm_GlobalTheory_Mem_StagesInhab_exists_stages_over
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_bb.hex_13.Thm_GlobalTheory_Mem_BaseExt_exists_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem
open Formalism.BasicNotions NumberField IsDedekindDomain
open GlobalTheory.Mem.StagesInhab
namespace GlobalTheory.Mem.StagesInhab
theorem _root_.solution (P : Pre) (hP : HasLetters P) (D : ℕ) (S₀ S₁ S₂ : Finset ℂ)
    (h₀ : ∀ z ∈ S₀, IsAlgebraic ℚ z) (h₁ : ∀ z ∈ S₁, IsAlgebraic ℚ z) (h₂ : ∀ z ∈ S₂, IsAlgebraic ℚ z) :
    ∃ X : Stages, X.B.toPre = P ∧ (∀ z ∈ S₀, ∃ x ∈ X.B.Ks, X.B.embLL x = z) ∧
      (∀ z ∈ S₁, ∃ x ∈ X.B.LL0, X.B.embLL x = z) ∧ (∀ z ∈ S₂, ∃ x : X.B.LL, X.B.embLL x = z) ∧
      X.W.Drows = D ∧ X.W.Dall = D ∧ (∀ u, Nontrivial (X.W.Mu u)) ∧
      (∀ u i, Nonempty ((X.C.mem u).C.cls i)) ∧ Nonempty X.G.jet.Sit := by
  obtain ⟨B, rfl, a, b, c⟩ := BaseExt.exists_base P S₀ S₁ S₂ h₀ h₁ h₂
  obtain ⟨X, rfl, h⟩ := exists_stages_over B hP D
  exact ⟨X, rfl, a, b, c, h⟩
end GlobalTheory.Mem.StagesInhab
