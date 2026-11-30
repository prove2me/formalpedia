-- Prove2me | solution 1 for GlobalTheory.LocAcyc.zmodTensorAct_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:48:06.903193+00:00
-- url     : https://prove2.me/submissions/c011b4c7-4651-4453-a075-139828a8e2c0

import Mathlib
import Definitions.hex_a4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFibMapAlgebraMap
import Definitions.hex_6d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorBaseChangeZmod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LocAcyc
namespace GlobalTheory.LocAcyc
theorem _root_.solution (U B : Type) [CommRing U] [CommRing B] [Algebra U B] (q : ℕ)
    (D : Type) [CommRing D] [Algebra U D] (act : Multiplicative (ZMod q) →* (D ≃ₐ[U] D))
    (b : B) (x : D) (g : Multiplicative (ZMod q)) :
    zmodTensorAct U B q D act g (b ⊗ₜ x) = b ⊗ₜ act g x := by simp [zmodTensorAct]
end GlobalTheory.LocAcyc
