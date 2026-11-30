-- Prove2me | solution 1 for PI.FockOneDegW.Swap.rename_omE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:12:45.100227+00:00
-- url     : https://prove2.me/submissions/a1610e15-c581-4d1b-a043-3eee65aff64c

import Definitions.hex_2f.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_OneDegOfHalves
import Definitions.hex_81.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_OmEDiagMonomial
import Definitions.hex_0f.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_KroneckerOneRightSwap
import Theorems.hex_fb.hex_e7.Thm_PI_FockOneDegW_Swap_rename_lowB
import Theorems.hex_44.hex_f8.Thm_PI_FockOneDegW_Swap_rename_raiB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix FockH1Action MvPolynomial
open PI PI.FockOneDegW PI.FockOneDegW.Swap
open PI.FockOneDegW PI.FockOneDegW.Diag
variable {p q r s : ℕ}
namespace PI.FockOneDegW.Swap
theorem _root_.solution (l l' : Ln p q r s) (P : Pol p q r s) :
    rename (sw p q r s) (omE l l' P) =
      omE (sw p q r s l) (sw p q r s l') (rename (sw p q r s) P) := by
  unfold omE
  simp only [LinearMap.add_apply, Module.End.mul_apply, map_add, rename_raiB, rename_lowB]
  congr 1
  by_cases h : l = l'
  · subst h
    simp
  · have h' : sw p q r s l ≠ sw p q r s l' := fun e => h ((sw p q r s).injective e)
    simp [h, h']
end PI.FockOneDegW.Swap
