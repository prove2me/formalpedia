-- Prove2me | solution 1 for PIW.NormChiNBi.hA_left_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:04:49.555043+00:00
-- url     : https://prove2.me/submissions/4389c59b-fe12-40bf-bd43-33451ad6a25c

import Definitions.hex_d6.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNCut
import Definitions.hex_de.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterNormMatrixInverse_FmatMulInv
import Theorems.hex_f9.hex_71.Thm_P2M_PIW_NormChiNBi_fmat_mul__a864771a7962
import Theorems.hex_4c.hex_64.Thm_P2M_PIW_NormChiNBi_hA_fmat__57d7c9f61b45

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
theorem _root_.solution (k : I.Gf) (x y : VA I) : hA I x (I.fmat k *ᵥ y) = hA I (I.fmat k⁻¹ *ᵥ x) y := by
  have h := hA_fmat' I k⁻¹ x (I.fmat k *ᵥ y)
  have h1 : I.fmat 1 = 1 := rfl
  rw [mulVec_mulVec, ← fmat_mul', inv_mul_cancel, h1, one_mulVec] at h
  exact h.symm
end PIW.NormChiNBi
