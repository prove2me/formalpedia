-- Prove2me | solution 1 for GlobalTheory.UnipotentWeights.prod_single_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:31:39.068735+00:00
-- url     : https://prove2.me/submissions/35b124cf-a3c8-4cfc-9849-243f7c90b918

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_34.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialRepTransvectionEntries
import Definitions.hex_61.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TransvectionWeightVecExpansion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.AlgWtHW
open GlobalTheory GlobalTheory.UnipotentWeights
namespace GlobalTheory.UnipotentWeights
theorem _root_.solution {n : ℕ} (d : Fin n → ℂ) (i : Fin n) :
    ∏ l, d l ^ ((Pi.single i (1 : ℤ) : Fin n → ℤ) l) = d i := by
  rw [Finset.prod_eq_single i]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · intro h; exact absurd (Finset.mem_univ i) h
end GlobalTheory.UnipotentWeights
