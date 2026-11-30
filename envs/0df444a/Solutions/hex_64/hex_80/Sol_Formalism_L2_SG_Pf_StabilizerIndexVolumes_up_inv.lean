-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerIndexVolumes.up_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:07:55.752596+00:00
-- url     : https://prove2.me/submissions/41503b82-c42d-4a4b-9749-92293ce9fb20

import Mathlib
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_bb.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_DiagMulOfBt
import Theorems.hex_f4.hex_06.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_uni_inv
import Theorems.hex_96.hex_ce.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_bt
import Theorems.hex_a1.hex_19.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_of
import Theorems.hex_21.hex_a0.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_det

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
theorem _root_.solution {A : Matrix (Fin N) (Fin N) K} (hA : Formalism.MainNotions.S.IsUpUni A) : Formalism.MainNotions.S.IsUpUni A⁻¹ := by
  obtain ⟨h1, h2⟩ := uni_inv Function.injective_id (up_bt hA) (fun i => (hA i i).2 rfl)
    (by rw [up_det hA]; exact isUnit_one)
  exact up_of h1 h2
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
