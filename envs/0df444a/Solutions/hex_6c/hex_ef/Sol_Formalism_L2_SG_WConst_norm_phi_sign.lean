-- Prove2me | solution 1 for Formalism.L2.SG.WConst.norm_phi_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:30:25.819752+00:00
-- url     : https://prove2.me/submissions/83453f6d-9105-4d0f-b830-3e23bcee968d

import Definitions.hex_2c.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstA
import Definitions.hex_4b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataConc
import Definitions.hex_d0.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence
import Definitions.hex_ff.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.WConst
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.RealObj Formalism.MainNotions.S.LocalSplitGroups
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.WConst
theorem _root_.solution (v : InfinitePlace X.B.I.F) (k : ℕ) (t : D.host.E) :
    ‖X.B.I.φ v (X.ιE.symm ((-1) ^ k * t))‖ = ‖Formalism.MainNotions.S.embS D (X.pl v) t‖ := by
  rw [X.φ_eq, RingEquiv.apply_symm_apply, map_mul, map_pow, map_neg, map_one, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul]
end Formalism.L2.SG.WConst
