-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerIndexVolumes.lo_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:10:27.924088+00:00
-- url     : https://prove2.me/submissions/78c55e16-66d1-4c53-ba33-afccdaaa5199

import Mathlib
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_bb.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_DiagMulOfBt
import Theorems.hex_f1.hex_c2.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_diag_mul_of_bt
import Theorems.hex_6c.hex_14.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_lo_bt
import Theorems.hex_99.hex_a9.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_lo_of
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {K : Type*} [Field K] {N : ℕ}
namespace Formalism.L2.SG.Pf.StabilizerIndexVolumes
theorem _root_.solution {A B : Matrix (Fin N) (Fin N) K} (hA : Formalism.MainNotions.S.IsLoUni A) (hB : Formalism.MainNotions.S.IsLoUni B) :
    Formalism.MainNotions.S.IsLoUni (A * B) := by
  refine lo_of ((lo_bt hA).mul (lo_bt hB)) fun i => ?_
  rw [diag_mul_of_bt OrderDual.toDual.injective (lo_bt hA) (lo_bt hB), (hA i i).2 rfl, (hB i i).2 rfl, one_mul]
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
