-- Prove2me | solution 1 for PositivityTheory.LocInh.fund
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:41:28.222592+00:00
-- url     : https://prove2.me/submissions/bdddfbeb-2b8b-4d3c-ba3b-1daabce65616

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Definitions.hex_3f.hex_f7.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FundIotaTANeZero
import Theorems.hex_f6.hex_38.Thm_PositivityTheory_LocInh_fund_eigen
import Theorems.hex_98.hex_24.Thm_PositivityTheory_LocInh_fund_read
import Theorems.hex_cf.hex_0c.Thm_PositivityTheory_LocInh_fund_core
import Theorems.hex_84.hex_a6.Thm_P2M_PositivityTheory_LocInh_fund__CD_qB_9533eb1de63a
import Theorems.hex_6b.hex_f8.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_mem_fil_zero_iff
import Theorems.hex_69.hex_57.Thm_P2M_PositivityTheory_LocInh__B_cB_f1900dbe845a
import Theorems.hex_28.hex_c5.Thm_PositivityTheory_LocInh_bcris_surj
import Theorems.hex_7d.hex_13.Thm_PositivityTheory_LocInh_frob_cB_injective
import Theorems.hex_df.hex_d8.Thm_PositivityTheory_LocInh_frob_phi_tA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh
theorem _root_.solution (b : Per6.Bcris l) (hφ : Per6.φB l b = b) (hb : ιCD l b ∈ Per6.FilD l 0) :
    ∃ q : ℚ_[l], qB l q = b := by
  obtain ⟨m, n, y, h⟩ := bcris_surj b
  obtain ⟨z, hz⟩ := (IsPerfectoidField.mem_fil_zero_iff ℂ_[l] l).1 hb
  obtain ⟨q, hq⟩ := fund_core
    (fund_eigen frob_cB_injective φB_cB (map_natCast _ l) frob_phi_tA hφ h)
    (fund_read (ιCD_fac l)
      (IsPerfectoidField.algebraMap_bDeRham_injective (K := ℂ_[l]) (p := l)) cD_apply hz h)
  exact ⟨q, ιCD_injective ((fund_ιCD_qB q).trans
    ((congrArg (algebraMap (Per6.BdRp l) (Per6.BdR l)) hq).symm.trans hz.symm))⟩
end PositivityTheory.LocInh
