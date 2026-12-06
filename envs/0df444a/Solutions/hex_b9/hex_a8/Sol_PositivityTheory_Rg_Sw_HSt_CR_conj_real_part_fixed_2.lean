-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.HSt.CR.conj_real_part_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:26:33.325814+00:00
-- url     : https://prove2.me/submissions/517ed499-2c2c-4b02-b485-678374069f6e

import Definitions.hex_7b.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_LocSec
import Definitions.hex_42.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_IILeft
import Definitions.hex_82.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ConjImaginaryPartFixed
import Theorems.hex_2f.hex_2a.Thm_PositivityTheory_Rg_Sw_HSt_CR_sig_sig
import Theorems.hex_eb.hex_f5.Thm_PositivityTheory_Rg_Sw_HSt_CR_sig_add
import Theorems.hex_f5.hex_21.Thm_PositivityTheory_Rg_Sw_HSt_CR_sig_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.CR
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.HSt.CR
theorem _root_.solution (Z : M2 n) : sig (Z1 Z) = Z1 Z := by
  have hc : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, map_ofNat]
  rw [Z1, sig_smul, sig_add, sig_sig, hc, add_comm]
end PositivityTheory.Rg.Sw.HSt.CR
