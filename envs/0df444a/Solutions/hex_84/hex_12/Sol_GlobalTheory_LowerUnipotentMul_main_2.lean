-- Prove2me | solution 2 for GlobalTheory.LowerUnipotentMul.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:45:52.912194+00:00
-- url     : https://prove2.me/submissions/e7fd2fee-fe92-4448-a24e-00077bdc42fa

import Definitions.hex_dd.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBCovN
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_aa.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLoUniMul
import Theorems.hex_94.hex_d9.Thm_GlobalTheory_LowerUnipotentMul_isLoUni_mul
import Theorems.hex_d4.hex_9b.Thm_Formalism_L2_SG_Pf_isLoUni_mul
import Theorems.hex_bb.hex_19.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_isLoUni_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u_1
open GlobalTheory GlobalTheory.LowerUnipotentMul
open Matrix
namespace GlobalTheory.LowerUnipotentMul
theorem _root_.solution : ∀ {R : Type u_1} [inst : CommRing R] {n : ℕ} {l l' : Matrix (Fin n) (Fin n) R},
    Formalism.MainNotions.S.IsLoUni l → Formalism.MainNotions.S.IsLoUni l' → Formalism.MainNotions.S.IsLoUni (l * l') :=
  fun hl hl' => isLoUni_mul hl hl'
end GlobalTheory.LowerUnipotentMul
