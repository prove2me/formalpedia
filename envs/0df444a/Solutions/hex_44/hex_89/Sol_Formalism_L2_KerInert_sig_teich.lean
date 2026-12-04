-- Prove2me | solution 1 for Formalism.L2.KerInert.sig_teich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:10:41.536566+00:00
-- url     : https://prove2.me/submissions/2d05b5a1-d5a6-43b1-8f27-4800295dd165

import Definitions.hex_e8.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementBe
import Definitions.hex_28.hex_36.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSv
import Definitions.hex_69.hex_ff.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWHolds
import Definitions.hex_89.hex_97.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_BeProp
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open MvPowerSeries Formalism.MainNotions.GL3Theta Formalism.L2.G.Pend Formalism.MainNotions.J
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.L2.KerInert
theorem _root_.solution (y : kb p) :
    Formalism.MainNotions.FormalGroupSystem.sigW p (WittVector.teichmuller p y) = WittVector.teichmuller p (y ^ p) := by
  ext n
  show (WittVector.frobenius (WittVector.teichmuller p y)).coeff n = _
  rw [WittVector.coeff_frobenius_charP]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
  · rw [WittVector.teichmuller_coeff_pos p y n hn, WittVector.teichmuller_coeff_pos p _ n hn,
      zero_pow hp.out.ne_zero]
end Formalism.L2.KerInert
