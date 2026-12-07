-- Prove2me | solution 1 for GlobalTheory.T.det_row_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:05:37.826354+00:00
-- url     : https://prove2.me/submissions/a044a01c-82a9-4004-8720-06532b627051

import Mathlib
import Definitions.hex_b9.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetRowRep
import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_13.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetRowRepStatement
import Theorems.hex_3f.hex_7b.Thm_GlobalTheory_CompanionTheory_LFUDom_det_rowRep_eq_zpow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.LFUDom
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (i j : ℕ) (c : Fin j → 𝓀[F]), GeneralLinearGroup.det (rowRep i j c) = uniformizerUnit F ^ ((i : ℤ) + j) := by
  first | exact @GlobalTheory.CompanionTheory.LFUDom.det_rowRep_eq_zpow | exact GlobalTheory.CompanionTheory.LFUDom.det_rowRep_eq_zpow | (intros; apply GlobalTheory.CompanionTheory.LFUDom.det_rowRep_eq_zpow <;> assumption)
end _root_.GlobalTheory.T
