-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualLatticeBasisExists_proof_9a89227d5e7b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:19:15.405509+00:00
-- url     : https://prove2.me/submissions/e36506eb-bbc2-4d70-8afc-359f02c4ffb0

import Mathlib
import Definitions.hex_9a.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsLineDegreeDual
import Definitions.hex_d6.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLatticeBasisExists
import Theorems.hex_7b.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_DualLatticeBasisExistsAlt_dualLattice_fg_fb692fb3b67a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix NumberField
noncomputable section
open DualLatticeBasisExistsAlt
namespace GroundTheory.Heights₂.Heights
namespace DualLatticeBasisExists
theorem _root_.solution : DualLatticeBasisExists.Statement := by
  intro K _ _ i F
  classical
  have : Module.Finite ℤ (dualLattice F) := Module.Finite.iff_fg.mpr (dualLattice_fg F)
  exact ⟨Module.Free.ChooseBasisIndex ℤ (dualLattice F), inferInstance, inferInstance,
    ⟨Module.Free.chooseBasis ℤ (dualLattice F)⟩⟩
end DualLatticeBasisExists
end GroundTheory.Heights₂.Heights
