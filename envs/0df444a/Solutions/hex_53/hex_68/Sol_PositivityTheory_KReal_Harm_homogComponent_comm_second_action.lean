-- Prove2me | solution 1 for PositivityTheory.KReal.Harm.homogComponent_comm_second_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:33:13.849315+00:00
-- url     : https://prove2.me/submissions/542db9af-b1d4-4080-84fc-f36d924649eb

import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Definitions.hex_25.hex_d8.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreHarm
import Theorems.hex_53.hex_90.Thm_PI_FockOneDegW_Swap_hc_rename
import Theorems.hex_25.hex_8f.Thm_PI_FockOneDegW_Swap_rename_fockAct2
import Theorems.hex_2d.hex_1e.Thm_PI_FockOneDegW_Swap_rename_sw_injective
import Theorems.hex_70.hex_15.Thm_PI_FockOneDegW_kernel_highest_weight


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
open PositivityTheory.KReal.Harm
variable {p q r s : ℕ}
namespace PositivityTheory.KReal.Harm
theorem _root_.solution {a b : Ix r s} (h : sameBlock a b) (e : ℕ) (P : Pol p q r s) :
    homogeneousComponent e (fockAct2 p q r s (Eab a b) P) =
      fockAct2 p q r s (Eab a b) (homogeneousComponent e P) := by
  apply PI.FockOneDegW.Swap.rename_sw_injective p q r s
  rw [← PI.FockOneDegW.Swap.hc_rename, PI.FockOneDegW.Swap.rename_fockAct2,
    PI.FockOneDegW.kernel_highest_weight r s p q a b h, PI.FockOneDegW.Swap.hc_rename,
    PI.FockOneDegW.Swap.rename_fockAct2]
end PositivityTheory.KReal.Harm
