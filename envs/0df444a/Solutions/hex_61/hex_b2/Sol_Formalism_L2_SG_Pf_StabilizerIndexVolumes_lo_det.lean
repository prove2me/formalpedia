-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerIndexVolumes.lo_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:12:41.341868+00:00
-- url     : https://prove2.me/submissions/02c8d799-7684-4dba-8f99-f97cda1d42aa

import Mathlib
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_bb.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_DiagMulOfBt
import Theorems.hex_6c.hex_14.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_lo_bt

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
theorem _root_.solution {L : Matrix (Fin N) (Fin N) K} (h : Formalism.MainNotions.S.IsLoUni L) : L.det = 1 := by
  rw [Matrix.det_of_lowerTriangular (M := L) (lo_bt h)]
  exact Finset.prod_eq_one fun i _ => (h i i).2 rfl
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
