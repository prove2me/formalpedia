-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerIndexVolumes.up_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:10:01.521906+00:00
-- url     : https://prove2.me/submissions/6bf984df-9311-40a8-a731-a106f19f1f00

import Mathlib
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_bb.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_DiagMulOfBt
import Theorems.hex_f1.hex_c2.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_diag_mul_of_bt
import Theorems.hex_96.hex_ce.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_bt
import Theorems.hex_a1.hex_19.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_of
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
theorem _root_.solution {A B : Matrix (Fin N) (Fin N) K} (hA : Formalism.MainNotions.S.IsUpUni A) (hB : Formalism.MainNotions.S.IsUpUni B) :
    Formalism.MainNotions.S.IsUpUni (A * B) := by
  refine up_of ((up_bt hA).mul (up_bt hB)) fun i => ?_
  rw [diag_mul_of_bt Function.injective_id (up_bt hA) (up_bt hB), (hA i i).2 rfl, (hB i i).2 rfl, one_mul]
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
