-- Prove2me | solution 1 for PI.FockOneDegW.Swap.hwHarmDeg2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:49:34.397384+00:00
-- url     : https://prove2.me/submissions/7734635d-05e7-4bd9-8282-fcb3ce7c0d7d

import Definitions.hex_2f.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_OneDegOfHalves
import Definitions.hex_81.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_OmEDiagMonomial
import Definitions.hex_0f.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_KroneckerOneRightSwap
import Theorems.hex_b7.hex_fc.Thm_PI_FockOneDegW_Swap_isHW_map
import Theorems.hex_7e.hex_a6.Thm_PI_FockOneDegW_Swap_minusPart_rename
import Theorems.hex_86.hex_bb.Thm_PI_FockOneDegW_Swap_rename_fockAct1
import Theorems.hex_25.hex_8f.Thm_PI_FockOneDegW_Swap_rename_fockAct2
import Theorems.hex_2d.hex_1e.Thm_PI_FockOneDegW_Swap_rename_sw_injective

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
theorem _root_.solution (hT : HwHarmDeg) (p q r s : ℕ) (μ : Ix r s → ℚ) (e : ℕ) (v : Pol p q r s)
    (hv : v ∈ homog (Ix p q × Ix r s) e) (hw : IsHW (fockAct2 p q r s) μ v)
    (hh : ∀ Z : Mat p q, IsPC Z → minusPart (fockAct1 p q r s Z) v = 0) :
    (e : ℚ) = degW (cPair p q) μ := by
  have hint : ∀ (X : Mat r s) (w : Pol p q r s),
      fockAct1 r s p q X (swL p q r s w) = swL p q r s (fockAct2 p q r s X w) :=
    fun X w => (rename_fockAct2 X w).symm
  have hw' := isHW_map (fockAct2 p q r s) (fockAct1 r s p q) (swL p q r s)
    (rename_sw_injective p q r s) hint μ v hw
  have hv' : rename (sw p q r s) v ∈ homog (Ix r s × Ix p q) e :=
    (mem_homogeneousSubmodule _ _).2 (((mem_homogeneousSubmodule _ _).1 hv).rename_isHomogeneous)
  have hh' : Harm2 (rename (sw p q r s) v) := by
    intro Z hZ
    rw [← minusPart_rename (sw p q r s) (fockAct1 p q r s Z) (fockAct2 r s p q Z)
      (fun Q => (rename_fockAct1 Z Q).symm) v, hh Z hZ, map_zero]
  exact hT r s p q μ e (rename (sw p q r s) v) hv' hw' hh'
end PI.FockOneDegW.Swap
