-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DenseKFin.exists_entry_nhds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:26:26.08248+00:00
-- url     : https://prove2.me/submissions/c6d142b2-6c17-4e11-ab3b-c6ef6c2dc9f2

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DenseKFiniteVectorsUnitaryGroupRep
import Definitions.hex_6b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompactSpaceMaximalCompactUnitaryInfinite
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_3a.hex_48.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFCA
import Definitions.hex_3b.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KFiniteVectorsDense
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DenseKFin
variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
namespace GlobalTheory.CompanionTheory.DenseKFin
theorem _root_.solution {n : ℕ} {N : Set (Matrix (Fin n) (Fin n) A)} (hN : N ∈ 𝓝 (0 : Matrix (Fin n) (Fin n) A)) :
    ∃ V ∈ 𝓝 (0 : A), ∀ m : Matrix (Fin n) (Fin n) A, (∀ i j, m i j ∈ V) → m ∈ N := by
  let N' : Set (Fin n → Fin n → A) := N
  have hN' : N' ∈ 𝓝 (0 : Fin n → Fin n → A) := hN
  rw [nhds_pi, Filter.mem_pi] at hN'
  obtain ⟨I, -, t, ht, hs⟩ := hN'
  have key : ∀ i, ∃ V ∈ 𝓝 (0 : A), ∀ r : Fin n → A, (∀ j, r j ∈ V) → r ∈ t i := by
    intro i
    have h := ht i
    rw [nhds_pi, Filter.mem_pi] at h
    obtain ⟨J, -, s, hs', hss⟩ := h
    exact ⟨⋂ j, s j, Filter.iInter_mem.2 hs', fun r hr => hss fun j _ => Set.mem_iInter.1 (hr j) j⟩
  choose V hV hVt using key
  exact ⟨⋂ i, V i, Filter.iInter_mem.2 hV, fun m hm => hs fun i _ => hVt i _ fun j => Set.mem_iInter.1 (hm i j) i⟩
end GlobalTheory.CompanionTheory.DenseKFin
