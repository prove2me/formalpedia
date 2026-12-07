-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh__B_tB_51072eaff34b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:45:10.822883+00:00
-- url     : https://prove2.me/submissions/5a6009d7-0139-46f2-ae0e-207a841aaf0f

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Theorems.hex_19.hex_e1.Thm_P2M_PositivityTheory_LocInh_GaloisCommutant_cB__A_fd24baafa07f
import Theorems.hex_c5.hex_f4.Thm_PositivityTheory_LocInh_GaloisCommutant_tB_eq
import Theorems.hex_46.hex_63.Thm_P2M_PositivityTheory_LocInh__B_cB_b8c15f0be927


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
open GaloisCommutant
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh
theorem _root_.solution (g : GQ l) : Per6.σB g (tB l) = qB l ((χQ l g : ℚ_[l]ˣ) : ℚ_[l]) * tB l := by
  rw [tB_eq, σB_cB, Per6.galCris_tA, map_mul, cB_χA]
end PositivityTheory.LocInh
