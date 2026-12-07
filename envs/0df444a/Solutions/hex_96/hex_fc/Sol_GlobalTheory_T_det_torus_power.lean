-- Prove2me | solution 1 for GlobalTheory.T.det_torus_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:05:23.364691+00:00
-- url     : https://prove2.me/submissions/677e614b-7c28-4e7e-8641-559a3f6c9be2

import Mathlib
import Definitions.hex_b6.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetTorusPower
import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_46.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetTorusPowerStatement
import Theorems.hex_f4.hex_02.Thm_GlobalTheory_CompanionTheory_LFUDom_det_torusPow_eq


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
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) (l : Fin n → ℤ), GeneralLinearGroup.det (torusPow F n l) = uniformizerUnit F ^ (∑ i, l i) := by
  first | exact @GlobalTheory.CompanionTheory.LFUDom.det_torusPow_eq | exact GlobalTheory.CompanionTheory.LFUDom.det_torusPow_eq | (intros; apply GlobalTheory.CompanionTheory.LFUDom.det_torusPow_eq <;> assumption)
end _root_.GlobalTheory.T
