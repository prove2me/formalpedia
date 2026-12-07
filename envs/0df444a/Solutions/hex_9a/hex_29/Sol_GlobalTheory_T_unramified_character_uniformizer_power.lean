-- Prove2me | solution 1 for GlobalTheory.T.unramified_character_uniformizer_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:17:40.237465+00:00
-- url     : https://prove2.me/submissions/9aebdab2-94e2-48b4-82e6-20b68b7e1a3c

import Mathlib
import Definitions.hex_8b.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCharacterUniformizerPower
import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_6c.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCharacterUniformizerPowerStatement
import Theorems.hex_a0.hex_4f.Thm_GlobalTheory_CompanionTheory_LFUDom_mp_uniformizerUnit_zpow_half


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
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (m t : ℤ), Ad3.mp (uniformizerUnit F ^ m) ((t : ℂ) / 2) = sqrtQ F ^ (-(t * m)) := by
  first | exact @GlobalTheory.CompanionTheory.LFUDom.mp_uniformizerUnit_zpow_half | exact GlobalTheory.CompanionTheory.LFUDom.mp_uniformizerUnit_zpow_half | (intros; apply GlobalTheory.CompanionTheory.LFUDom.mp_uniformizerUnit_zpow_half <;> assumption)
end _root_.GlobalTheory.T
