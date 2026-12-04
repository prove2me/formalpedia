-- Prove2me | solution 1 for Formalism.L2.G.Pend.derAt_C_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:01:39.630465+00:00
-- url     : https://prove2.me/submissions/696b25da-9dc9-4f9d-a1ab-bbf26ee05a46

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial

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
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (_root_.Formalism.L2.G.Pend.K0 p) Kc] [Algebra X.G.Kf Kc]
namespace Formalism.L2.G.Pend
theorem _root_.solution (j : ℕ) (n : X.ZA j →₀ ℕ) (a : Kc) (f : MvPowerSeries (X.ZA j) Kc) :
    derAt X Kc j n (MvPowerSeries.C a * f) = a * derAt X Kc j n f := by
  unfold derAt
  split_ifs
  · rw [MvPowerSeries.coeff_C_mul]
    ring
  · rw [mul_zero]
end Formalism.L2.G.Pend
