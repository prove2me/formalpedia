-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Cass.sphericalProduct_A4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:05:10.33963+00:00
-- url     : https://prove2.me/submissions/7a4a8b06-cf86-4d04-b6ac-7eede25bd57a

import Mathlib
import Definitions.hex_f3.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_IsJointGenEig
import Definitions.hex_a7.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjMemFixedPiN
import Definitions.hex_d7.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetProjectionSurjectiveHoldsStatement
import Definitions.hex_2c.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCharacterExistsUniqueStatement
import Definitions.hex_6e.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetLemmaHolds
import Theorems.hex_d5.hex_aa.Thm_GlobalTheory_CompanionTheory_Cass_proj_mem_fixed_piN
import Theorems.hex_25.hex_70.Thm_GlobalTheory_T_hecke_character_exists_unique
import Theorems.hex_1e.hex_47.Thm_GlobalTheory_T_jacquet_projection_surjective_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Cass
namespace GlobalTheory.CompanionTheory.Cass
theorem _root_.solution : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G], PositivityTheory.SphericalProduct.A4 G := by
  intro G _ _ _
  unfold PositivityTheory.SphericalProduct.A4
  intro D V _ _ π hπ hex
  obtain ⟨t, ht⟩ := hex
  refine ⟨fun v => GlobalTheory.CompanionTheory.Cass.proj_mem_fixed_piN G D V π v, ?_⟩
  have hsm : GlobalTheory.PRep.IsSmooth π := by
    unfold GlobalTheory.PRep.IsAdmissible at hπ
    exact hπ.1
  have hH := GlobalTheory.T.hecke_character_exists_unique
  unfold PositivityTheory.Lbc.HeckeExistsUnique at hH
  obtain ⟨U, hU, -⟩ := hH G D.J D.isOpen_J D.isCompact_J V π hsm (t : G)
  exact GlobalTheory.T.jacquet_projection_surjective_holds G D V π hπ t ht U hU
end GlobalTheory.CompanionTheory.Cass
