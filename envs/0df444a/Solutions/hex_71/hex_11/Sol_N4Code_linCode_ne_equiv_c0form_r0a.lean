-- Prove2me | solution 1 for N4Code.linCode_ne_equiv_c0form_r0a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:15:01.578757+00:00
-- url     : https://prove2.me/submissions/f80deb27-1ed9-4007-bc9c-e8ec4ecfbbf1

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_70.hex_f3.Thm_N4Code_linCode_equiv_sorted

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n b c k : ℕ} (hsum : 1 + b + c = n) (hsumk : (k + 1) + (k + 1) + (k - 2) = n)
    (hb : Odd b) (hc : Odd c) (hk : 3 ≤ k) :
    ¬ Equivalent (linCode 1 b c hsum) (linCode (k + 1) (k + 1) (k - 2) hsumk) := by
  intro h
  have hs := linCode_equiv_sorted hsum hsumk h
  have hb1 : 1 ≤ b := by rcases hb with ⟨m, hm⟩; omega
  have hc1 : 1 ≤ c := by rcases hc with ⟨m, hm⟩; omega
  have hmin1 : min 1 (min b c) = 1 := by omega
  have hmax1 : max 1 (max b c) = max b c := by omega
  by_cases hk4 : 4 ≤ k
  · -- min differs: 1 vs k−2 ≥ 2
    have hm := hs.2.1
    have hkmin : min (k + 1) (min (k + 1) (k - 2)) = k - 2 := by omega
    rw [hmin1, hkmin] at hm
    omega
  · -- k = 3: max differs
    have hk3 : k = 3 := by omega
    have hm := hs.1
    have hmaxk : max (k + 1) (max (k + 1) (k - 2)) = k + 1 := by omega
    rw [hmax1, hmaxk, hk3] at hm
    have hmaxeq : max b c = 4 := by omega
    have hbc : b + c = 8 := by omega
    rcases hb with ⟨m, hm⟩
    rcases hc with ⟨m', hm'⟩
    omega
end N4Code
