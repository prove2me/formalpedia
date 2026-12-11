-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfLe.PrismComb.val_sg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T20:58:42.470809+00:00
-- url     : https://prove2.me/submissions/fc304d7f-a965-4cfb-8ccb-1bd5472b6bea

import Mathlib
import Definitions.hex_08.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BisimplicialActionSecondFactor
import Definitions.hex_f0.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValSuccAbove
import Theorems.hex_bd.hex_67.Thm_GlobalTheory_CompanionTheory_HopfLe_PrismComb_val_predAbove

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct GlobalTheory.CatCoh MainStatements.Hodge GlobalTheory.CompanionTheory.HodgeCx GlobalTheory.CompanionTheory.HopfLe
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfLe GlobalTheory.CompanionTheory.HopfLe.PrismComb
namespace GlobalTheory.CompanionTheory.HopfLe.PrismComb
theorem _root_.solution (q : ℕ) (i : Fin (q + 1)) (x : Fin (q + 2)) :
    ((sg q i x : Fin (q + 1)) : ℕ) = if (i : ℕ) < x then (x : ℕ) - 1 else x :=
  val_predAbove i x
end GlobalTheory.CompanionTheory.HopfLe.PrismComb
