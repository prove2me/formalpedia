-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PureTensor.exists_compact_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:36:17.671639+00:00
-- url     : https://prove2.me/submissions/032e02d2-fd32-4aff-af11-d7698ac37c3f

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_1f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureTensorDecompositionLocal
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PureTensor
namespace GlobalTheory.CompanionTheory.PureTensor
theorem _root_.solution {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] {x : X} {W : Set X} (hW : W ∈ nhds x) :
    ∃ U, IsCompact U ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ W := by
  obtain ⟨K, hK, hKW, hKc⟩ := local_compact_nhds hW
  have hb := loc_compact_Haus_tot_disc_of_zero_dim (H := X)
  obtain ⟨V, hV, hxV, hVK⟩ := hb.mem_nhds_iff.1 hK
  exact ⟨V, hKc.of_isClosed_subset hV.1 hVK, hV.2, hxV, hVK.trans hKW⟩
end GlobalTheory.CompanionTheory.PureTensor
