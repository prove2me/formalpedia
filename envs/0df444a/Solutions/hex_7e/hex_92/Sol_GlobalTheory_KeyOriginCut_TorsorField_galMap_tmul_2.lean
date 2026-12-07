-- Prove2me | solution 2 for GlobalTheory.KeyOriginCut.TorsorField.galMap_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:45:38.874554+00:00
-- url     : https://prove2.me/submissions/ebc4e1df-4a2b-4a1f-9a9d-c59db27f8bc9

import Mathlib
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_ba.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPairSplitSum
import Definitions.hex_0d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZmodTorsorFieldEqProdGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginCut GlobalTheory.KeyOriginCut.TorsorField
variable {K M : Type} [Field K] [CommRing M] [Algebra K M] {q : ℕ}
theorem solution (act : Multiplicative (ZMod q) →* (M ≃ₐ[K] M)) (a b : M) :
    galMap act (a ⊗ₜ b) = fun g => a * act g b := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
