-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.kernel_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:00:27.186064+00:00
-- url     : https://prove2.me/submissions/6e401d66-6b31-4324-9735-accf817e8a3c

import Definitions.hex_dc.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LatAtZeroUpd
import Definitions.hex_a5.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IntegralSpanCoordinates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset Formalism.MainNotions.G.LatticeSystems
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] {X : Sys p} (Y : Pend X)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (a a' : X.G.Kf) (v : X.Pl) (j : ℕ) (La : X.Lt j) (La' : X.Lt (j + 1)) (n : ℕ)
    (f : Matrix (Fin ((X.Pj (j + 1)).m + 1)) (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v) → ℚ) (G : (X.Pj j).Xsp) :
    T0 Y a a' v j La La' (n • f) G = (n : X.G.Kf) • T0 Y a a' v j La La' f G := by
  unfold T0 Traw
  rw [map_nsmul, smul_comm _ n, map_nsmul, smul_comm _ n, Nat.cast_smul_eq_nsmul]
end Formalism.MainNotions.FormalGroupSystem.Pf
