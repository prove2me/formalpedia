-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Crv.SplitProj.splitMap_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:24:09.746112+00:00
-- url     : https://prove2.me/submissions/28adcc28-8989-4851-83fa-e13c4cfe14d1

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_e6.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
open GlobalTheory.CompanionTheory.Ar.Crv
namespace GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
theorem _root_.solution {O k S : Type} [CommRing O] [Field k] (χ : S → (O →+* k)) (c : k) (a : O)
    (t : S) : splitMap χ (c ⊗ₜ[ℤ] a) t = c * χ t a := by
  simp [splitMap, Algebra.ofId_apply]
end GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
