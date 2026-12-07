-- Prove2me | solution 1 for GlobalTheory.T.whittaker_unipotent_equivariant_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:19:00.381358+00:00
-- url     : https://prove2.me/submissions/b66125a8-3977-4244-bb23-12dbb016d110

import Mathlib
import Definitions.hex_8f.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerUnipotentEquivariantHolds
import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_fc.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerUnipotentEquivariantHoldsStatement
import Theorems.hex_c2.hex_18.Thm_GlobalTheory_CompanionTheory_LFUDom_whittaker_unipotent_left_equivariant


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
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle), Ad3.IsStd ψ → ∀ (ν : Fˣ →* ℂˣ) (y : F) (g : GL (Fin 2) F),
  Ad3.LFS.s2 ψ ν (Ad3.uni2 y * g) = ((ψ y : Circle) : ℂ) * Ad3.LFS.s2 ψ ν g := by
  first | exact @GlobalTheory.CompanionTheory.LFUDom.whittaker_unipotent_left_equivariant | exact GlobalTheory.CompanionTheory.LFUDom.whittaker_unipotent_left_equivariant | (intros; apply GlobalTheory.CompanionTheory.LFUDom.whittaker_unipotent_left_equivariant <;> assumption)
end _root_.GlobalTheory.T
