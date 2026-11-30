-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerIndexVolumes.lo_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:00:29.888082+00:00
-- url     : https://prove2.me/submissions/d3d7db09-b476-4482-80a6-bdef2b3cceb5

import Mathlib
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_bb.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_DiagMulOfBt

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
theorem _root_.solution {L : Matrix (Fin N) (Fin N) K} (h : L.BlockTriangular OrderDual.toDual)
    (hd : ∀ i, L i i = 1) : Formalism.MainNotions.S.IsLoUni L := by
  intro i j
  refine ⟨fun hij => h (OrderDual.toDual_lt_toDual.mpr hij), ?_⟩
  rintro rfl
  exact hd i
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
