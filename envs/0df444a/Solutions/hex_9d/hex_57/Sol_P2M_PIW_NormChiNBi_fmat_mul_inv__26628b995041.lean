-- Prove2me | solution 1 for P2M_PIW_NormChiNBi_fmat_mul_inv__26628b995041
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:00:31.82536+00:00
-- url     : https://prove2.me/submissions/2dfa7f2e-19ed-40ba-9c42-95eadf346f3e

import Definitions.hex_d6.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNCut
import Definitions.hex_de.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterNormMatrixInverse_FmatMulInv
import Theorems.hex_f9.hex_71.Thm_P2M_PIW_NormChiNBi_fmat_mul__a864771a7962

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open PIW PIW.NormChiNBi
variable (I : AutInst)
namespace PIW.NormChiNBi
theorem _root_.solution (a : I.Gf) : I.fmat a * I.fmat a⁻¹ = 1 := by
  rw [← fmat_mul', mul_inv_cancel]
  rfl
end PIW.NormChiNBi
