-- Prove2me | solution 1 for P2M_GlobalTheory_T_uniformizer_zpow_mem_integers_iff__8112e0ac967f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:17:43.791776+00:00
-- url     : https://prove2.me/submissions/d86d71e3-a178-4e19-9e11-b09346d626a1

import Mathlib
import Definitions.hex_95.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerZpowMemIntegersIff
import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_e1.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerZpowMemIntegersIffStatement
import Theorems.hex_5d.hex_92.Thm_GlobalTheory_CompanionTheory_LFUDom_uniformizer_zpow_mem_integers_iff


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
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (z : ℤ), (GLnLocal.uniformizer F : F) ^ z ∈ 𝒪[F] ↔ 0 ≤ z := by
  first | exact @GlobalTheory.CompanionTheory.LFUDom.uniformizer_zpow_mem_integers_iff | exact GlobalTheory.CompanionTheory.LFUDom.uniformizer_zpow_mem_integers_iff | (intros; apply GlobalTheory.CompanionTheory.LFUDom.uniformizer_zpow_mem_integers_iff <;> assumption)
end _root_.GlobalTheory.T
