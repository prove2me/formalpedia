-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.exists_compactOpen_leviUnipotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:53:37.353528+00:00
-- url     : https://prove2.me/submissions/fe64bd29-b5be-402b-9b9c-0751fbd7ff09

import Mathlib
import Definitions.hex_93.hex_05.Def_GroundTheory_AutomorphicForms_LeviStagesJacquet
import Definitions.hex_77.hex_de.Def_GroundTheory_AutomorphicForms_LeviStagesExact
import Theorems.hex_65.hex_e5.Thm_GroundTheory_Automorphic_Parabolic_isClosedEmbedding_leviUnipotentToUnipotent
import Theorems.hex_d3.hex_a8.Thm_GroundTheory_Automorphic_Parabolic_exists_compactOpen_unipotentRadical


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β γ : Fin n → ℕ}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (s : Finset (leviUnipotent F n β γ)) :
    ∃ K : Subgroup (leviUnipotent F n β γ), IsCompact (K : Set (leviUnipotent F n β γ)) ∧
      IsOpen (K : Set (leviUnipotent F n β γ)) ∧ ∀ x ∈ s, x ∈ K := by
  classical
  obtain ⟨K₀, hKc, hKo, hK⟩ :=
    exists_compactOpen_unipotentRadical (s.image (leviUnipotentToUnipotent F n β γ))
  have he := isClosedEmbedding_leviUnipotentToUnipotent (F := F) (n := n) (β := β) (γ := γ)
  refine ⟨K₀.comap (leviUnipotentToUnipotent F n β γ), ?_, ?_, fun x hx => ?_⟩
  · rw [Subgroup.coe_comap]
    exact he.isCompact_preimage hKc
  · rw [Subgroup.coe_comap]
    exact hKo.preimage he.continuous
  · exact Subgroup.mem_comap.2 (hK _ (Finset.mem_image_of_mem _ hx))
end GroundTheory.Automorphic.Parabolic
