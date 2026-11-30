-- Prove2me | solution 1 for Formalism.L2.S.S7.IwasawaCovolume.volgU_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:05:51.230458+00:00
-- url     : https://prove2.me/submissions/6c87df49-a30e-41e2-b9cb-c83746634912

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_8a.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_IwasawaCovolume

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.IwasawaCovolume
open NumberField Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma
namespace Formalism.L2.S.S7.IwasawaCovolume
theorem _root_.solution (N : ℕ) : 0 < volgU N :=
  Finset.prod_pos fun i _ => div_pos (pow_pos (by positivity) _) (by exact_mod_cast Nat.factorial_pos i)
end Formalism.L2.S.S7.IwasawaCovolume
