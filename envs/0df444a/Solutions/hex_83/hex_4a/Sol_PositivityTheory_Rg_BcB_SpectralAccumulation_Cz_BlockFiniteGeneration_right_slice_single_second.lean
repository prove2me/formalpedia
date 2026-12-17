-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockFiniteGeneration.right_slice_single_second
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:24:49.937038+00:00
-- url     : https://prove2.me/submissions/7e5c6fea-7998-4030-887c-f03a7d646b19

import Definitions.hex_b2.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PBlocksDefs
import Definitions.hex_1a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetDiagonalBlockActsByInfinitesimalCharac
import Definitions.hex_6c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieDSingleLeviEmbEqZero
import Definitions.hex_e4.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliLeviFactorizationSum
import Definitions.hex_f9.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceTens
import Definitions.hex_50.hex_fb.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PBlocksFgA
import Theorems.hex_91.hex_2e.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockFiniteGeneration_right_slice_lie_second_block
import Theorems.hex_5f.hex_d7.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockFiniteGeneration_toL_single_nn
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs GlobalTheory.SmGL
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockFiniteGeneration
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r s : ℕ}
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockFiniteGeneration
theorem _root_.solution (m₁ : GA E r) (p q : Fin s) (x : Cinf E) (F : Sm E (r + s)) :
    sl1 m₁ (lie E (r + s) (toL (Matrix.single (Fin.natAdd r p) (Fin.natAdd r q) x)) F) =
      lie E s (toL (Matrix.single p q x)) (sl1 m₁ F) := by
  rw [toL_single_nn]
  exact right_slice_lie_second_block m₁ _ F
end PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockFiniteGeneration
