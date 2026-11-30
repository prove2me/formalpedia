-- Prove2me | solution 1 for GlobalTheory.DetDeriv.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:31:32.015895+00:00
-- url     : https://prove2.me/submissions/03b97aad-19a6-4097-9b0b-00c402292149

import Mathlib
import Definitions.hex_f7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationDetEqDoubleSumAdjugateEntry
import Theorems.hex_ac.hex_66.Thm_GlobalTheory_DetDeriv_derivation_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open GlobalTheory GlobalTheory.DetDeriv
namespace GlobalTheory.DetDeriv
theorem _root_.solution : ∀ {K R : Type} [CommRing K] [CommRing R] [Algebra K R] (δ : Derivation K R R)
    {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R),
    δ M.det = ∑ i, ∑ j, M.adjugate j i * δ (M i j) :=
  fun δ _ _ _ M => derivation_det δ M
end GlobalTheory.DetDeriv
