-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerIndexVolumes.lo_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:10:25.932622+00:00
-- url     : https://prove2.me/submissions/33865deb-3adb-4706-81ce-ca7e37af639b

import Mathlib
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_bb.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_DiagMulOfBt
import Theorems.hex_f4.hex_06.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_uni_inv
import Theorems.hex_6c.hex_14.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_lo_bt
import Theorems.hex_99.hex_a9.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_lo_of
import Theorems.hex_61.hex_b2.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_lo_det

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
theorem _root_.solution {A : Matrix (Fin N) (Fin N) K} (hA : Formalism.MainNotions.S.IsLoUni A) : Formalism.MainNotions.S.IsLoUni A⁻¹ := by
  obtain ⟨h1, h2⟩ := uni_inv OrderDual.toDual.injective (lo_bt hA) (fun i => (hA i i).2 rfl)
    (by rw [lo_det hA]; exact isUnit_one)
  exact lo_of h1 h2
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
