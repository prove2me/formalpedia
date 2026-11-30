-- Prove2me | solution 1 for GlobalTheory.PhiGam.Model.sen_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:17:23.738626+00:00
-- url     : https://prove2.me/submissions/ab01ee87-e4e9-4e9b-a64f-3eb1cf415a51

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
import Theorems.hex_98.hex_fd.Thm_GlobalTheory_PhiGam_Model_sen_one
import Theorems.hex_55.hex_80.Thm_GlobalTheory_PhiGam_Model_sen_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Model
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam
namespace GlobalTheory.PhiGam.Model
theorem _root_.solution (p : ℕ) [Fact p.Prime] (n : ℕ) (i : ZMod n) (x : ZMod p) :
    sen ((modModel p n).γ i) (lat (ZMod p) (-1)) x = if x = 1 then 1 else 0 := by
  split_ifs with h
  · subst h
    exact sen_one (k := ZMod p)
  · exact sen_ne (k := ZMod p) h
end GlobalTheory.PhiGam.Model
