-- Prove2me | solution 2 for GlobalTheory.LeviCut.GridScalarProof.mem_vanSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:20:51.904017+00:00
-- url     : https://prove2.me/submissions/c6e19d86-8a35-4452-a591-08918e644bc5

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]
namespace GlobalTheory.LeviCut.GridScalarProof
theorem _root_.solution {N : ℕ} {e : ℕ → ℕ → Module.End ℚ V} {lam : ℕ → ℤ} {s : Finset ℕ} {U : Module.End ℚ V} :
    U ∈ vanSub N e lam s ↔ ∀ (μ : ℕ → ℤ) (x : V), IsWt N e μ x → ∑ c ∈ s, μ c < ∑ c ∈ s, lam c → U x = 0 :=
  Iff.rfl
end GlobalTheory.LeviCut.GridScalarProof
