-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.CR.conj_real_part_fixed
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:18:04.04025+00:00
-- url     : https://prove2.me/submissions/9fd26d78-7f00-464c-9814-8198e84c64d2

import Definitions.hex_7b.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_LocSec
import Definitions.hex_42.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_IILeft
import Definitions.hex_82.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ConjImaginaryPartFixed
import Theorems.hex_eb.hex_f5.Thm_PositivityTheory_Rg_Sw_HSt_CR_sig_add
import Theorems.hex_2f.hex_2a.Thm_PositivityTheory_Rg_Sw_HSt_CR_sig_sig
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
theorem solution (Z : M2 n) : sig (Z1 Z) = Z1 Z := by
  have hc : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, map_ofNat]
  rw [Z1, sig_smul, sig_add, sig_sig, hc, add_comm]
