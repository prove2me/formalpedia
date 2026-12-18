-- Prove2me | solution 1 for GlobalTheory.Katz.cartier_primePow_pairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T23:21:30.541726+00:00
-- url     : https://prove2.me/submissions/cf525031-9afb-49d2-98cc-b60e36d9ab62

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_aa.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualConvPowPrimePowApplyPow
import Definitions.hex_a3.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualPrimePowConvPairing
import Theorems.hex_34.hex_e4.Thm_GlobalTheory_PDivGroup_convPow_primePow_apply_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
open GlobalTheory GlobalTheory.Katz
namespace GlobalTheory.Katz
theorem _root_.solution (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (h : (p : R) = 0)
    (G : PDivGroup p R) (n r : ℕ) (χ : CartierDual R (G.A n)) (a : G.A n) :
    (χ ^ p ^ r) (a ^ p ^ r) = χ (mulBy R (G.A n) (p ^ r) a) ^ p ^ r :=
  convPow_primePow_apply_pow p R h G n r χ a
end GlobalTheory.Katz
