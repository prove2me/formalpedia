-- Prove2me | solution 1 for N4Code.linCode_ne_equiv_c0form_r0b
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:15:02.848051+00:00
-- url     : https://prove2.me/submissions/4351fad5-ff24-4384-b19f-d3c43f4ca5d7

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_70.hex_f3.Thm_N4Code_linCode_equiv_sorted

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n b c k : ℕ} (hsum : 1 + b + c = n) (hsumk : k + 1 + k + (k - 1) = n)
    (hb : Odd b) (hc : Odd c) (hk : 3 ≤ k) :
    ¬ Equivalent (linCode 1 b c hsum) (linCode (k + 1) k (k - 1) hsumk) := by
  intro h
  have hs := linCode_equiv_sorted hsum hsumk h
  have hb1 : 1 ≤ b := by rcases hb with ⟨m, hm⟩; omega
  have hc1 : 1 ≤ c := by rcases hc with ⟨m, hm⟩; omega
  have hmin1 : min 1 (min b c) = 1 := by omega
  have hm := hs.2.1
  have hkmin : min (k + 1) (min k (k - 1)) = k - 1 := by omega
  rw [hmin1, hkmin] at hm
  omega
end N4Code
