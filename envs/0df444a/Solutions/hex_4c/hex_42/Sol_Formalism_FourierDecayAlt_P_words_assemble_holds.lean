-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.words_assemble_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:58:28.183199+00:00
-- url     : https://prove2.me/submissions/737eb0bb-b92a-4d15-ac71-e294a16cff13

import Definitions.hex_b5.hex_47.Def_Formalism_HermitianCurvature_StatementWd
import Definitions.hex_54.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferMatrixFactorization
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_ef.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftMatrixTransferConjTransposeCommute
import Definitions.hex_89.hex_3f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PartialFlipCommuteDiagScalarOfFree
import Definitions.hex_4d.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagScalarCommuteTransposedRMatrix
import Definitions.hex_65.hex_d4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordsAssembleHolds
import Theorems.hex_0c.hex_88.Thm_Formalism_FourierDecayAlt_P_Wd10_dualityList_of
import Theorems.hex_08.hex_33.Thm_Formalism_FourierDecayAlt_P_Wd5_wordModule_of
import Theorems.hex_b3.hex_0b.Thm_Formalism_FourierDecayAlt_P_Wd8_cwEigen_of
import Theorems.hex_8b.hex_69.Thm_Formalism_FourierDecayAlt_P_Wd8_uwProduct
import Theorems.hex_07.hex_97.Thm_Formalism_FourierDecayAlt_P_kappa_formula_holds
import Theorems.hex_2b.hex_bf.Thm_Formalism_FourierDecayAlt_P_plane_wave_vector_identity
import Theorems.hex_57.hex_22.Thm_Formalism_FourierDecayAlt_P_plane_wave_word_identity
import Theorems.hex_d5.hex_4f.Thm_Formalism_FourierDecayAlt_P_wd_siteStep_of
import Theorems.hex_1a.hex_9a.Thm_Formalism_FourierDecayAlt_P_word_matrix_entry_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.Wd
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.Wd.WordsAssemble := by
  intro _hInsMul hInsStar _hInsDiag hInsFree _hSlotP _hSlotM hStart _hExchP _hExchM hLetP hLetM hWF
    hTTF hE1 hE2 hE3 hE4 hXp hXm _hVecA _hVecB hDualP hDualM _hRhUU _hRhtUU
  have hWM : WordModule := Wd5.wordModule_of hStart hLetP hLetM hWF
  exact ⟨hWM, wd_siteStep_of hE1 hE2 hE3 hE4, word_matrix_entry_one,
    Wd8.cwEigen_of hE1 hE2 hXp hXm hTTF, Wd8.uwProduct,
    Wd10.dualityList_of hInsFree hInsStar hWF hWM hDualP hDualM, kappa_formula_holds,
    plane_wave_vector_identity, plane_wave_word_identity⟩
end Formalism.FourierDecayAlt.P
