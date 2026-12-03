-- Prove2me | solution 1 for Formalism.L2.G.Pend.xiOf_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:51:14.768004+00:00
-- url     : https://prove2.me/submissions/7c0df2c8-426e-4600-94fc-0fadccd64535

import Definitions.hex_d1.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetOfColSpanEq
import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
import Definitions.hex_84.hex_97.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_XiOfSpec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
  (ThF : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) Kc)
namespace Formalism.L2.G.Pend
theorem _root_.solution {v : X.Pl} {j : ℕ} (h : XiEx X Kc ThF v j) : IsXi X Kc ThF v j (xiOf X Kc ThF v j) := by
  rw [xiOf, dif_pos h]
  exact Classical.choose_spec h
end Formalism.L2.G.Pend
