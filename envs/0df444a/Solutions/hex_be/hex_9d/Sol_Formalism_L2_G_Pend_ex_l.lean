-- Prove2me | solution 1 for Formalism.L2.G.Pend.ex_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:42:33.526844+00:00
-- url     : https://prove2.me/submissions/d64f326a-13cc-4be2-bab6-031dc0a79e2c

import Definitions.hex_f9.hex_87.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSq
import Definitions.hex_1a.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionToCpAlgebraMap
import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Theorems.hex_f8.hex_2c.Thm_Formalism_L2_G_Pend_coeff_one_l_ne
import Theorems.hex_e5.hex_02.Thm_Formalism_MainNotions_J_cc_l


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
open MvPowerSeries Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p : ℕ} [Fact p.Prime] (g : G1 p)
namespace Formalism.L2.G.Pend
theorem _root_.solution (hex : PowerSeries.constantCoeff g.ex = 0) (hinv : PowerSeries.subst g.ex g.l = PowerSeries.X) :
    PowerSeries.subst g.l g.ex = PowerSeries.X := by
  have hE : PowerSeries.HasSubst g.ex := PowerSeries.HasSubst.of_constantCoeff_zero' hex
  have hL : PowerSeries.HasSubst g.l := PowerSeries.HasSubst.of_constantCoeff_zero' (cc_l g)
  have hu : IsUnit (PowerSeries.coeff 1 g.l) := (coeff_one_l_ne g hex hinv).isUnit
  have hQ : PowerSeries.subst g.l (g.l.substInvOfIsUnit hu) = PowerSeries.X :=
    PowerSeries.subst_substInvOfIsUnit_left g.l (cc_l g) hu
  have h1 : g.ex = g.l.substInvOfIsUnit hu := by
    calc g.ex = PowerSeries.subst g.ex (PowerSeries.X : PowerSeries ℂ_[p]) := (PowerSeries.subst_X hE).symm
      _ = PowerSeries.subst g.ex (PowerSeries.subst g.l (g.l.substInvOfIsUnit hu)) := by rw [hQ]
      _ = PowerSeries.subst (PowerSeries.subst g.ex g.l) (g.l.substInvOfIsUnit hu) :=
          PowerSeries.subst_comp_subst_apply hL hE _
      _ = PowerSeries.subst (PowerSeries.X : PowerSeries ℂ_[p]) (g.l.substInvOfIsUnit hu) := by rw [hinv]
      _ = g.l.substInvOfIsUnit hu := PowerSeries.X_subst _
  rw [h1]
  exact hQ
end Formalism.L2.G.Pend
