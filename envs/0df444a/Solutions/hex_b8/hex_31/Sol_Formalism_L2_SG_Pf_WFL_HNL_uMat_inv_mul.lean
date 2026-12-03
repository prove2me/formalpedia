-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WFL.HNL.uMat_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:25:03.583542+00:00
-- url     : https://prove2.me/submissions/2729b9e3-5acc-42b6-9012-12b61598683c

import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_55.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFLStepsLocHNProps
import Theorems.hex_4c.hex_7a.Thm_Formalism_L2_SG_Pf_Tau_uMat_mul
import Theorems.hex_0d.hex_e4.Thm_Formalism_L2_SG_Pf_Tau_uMat_one
import Theorems.hex_92.hex_2c.Thm_Formalism_L2_SG_Pf_WFL_uMat_mul
import Theorems.hex_ee.hex_d9.Thm_Formalism_L2_SG_Pf_WFL_uMat_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.SG.HidaSetting Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf.WFL.HNL
variable {n r : ℕ} {ε : Fin n → Bool} {e : Fin r → Fin n → ℂ} {z : Fin n → ℂ}
namespace Formalism.L2.SG.Pf.WFL.HNL
theorem _root_.solution (a : Formalism.REAL.UJ ε) : uMat a⁻¹ * uMat a = 1 := by
  rw [← Formalism.L2.SG.Pf.Tau.uMat_mul, inv_mul_cancel, Formalism.L2.SG.Pf.Tau.uMat_one]
end Formalism.L2.SG.Pf.WFL.HNL
