-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh_GaloisCommutant__D_mul_aux_81abe5fd2144
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:51:14.241412+00:00
-- url     : https://prove2.me/submissions/063d1aa4-e046-465a-ae49-336b18f63236

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Theorems.hex_cd.hex_ac.Thm_PositivityTheory_LocInh_GaloisCommutant_toBot_mul
import Theorems.hex_2e.hex_40.Thm_P2M_PositivityTheory_LocInh_GaloisCommutant__D_eq_smul_895a3cafaa62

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
open PositivityTheory.LocInh.GaloisCommutant
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh.GaloisCommutant
theorem _root_.solution (g h : GQ l) (b : Per6.BdR l) :
    Per6.σD (g * h) b = Per6.σD g (Per6.σD h b) := by
  rw [σD_eq_smul, σD_eq_smul, σD_eq_smul, toBot_mul, mul_smul]
end PositivityTheory.LocInh.GaloisCommutant
