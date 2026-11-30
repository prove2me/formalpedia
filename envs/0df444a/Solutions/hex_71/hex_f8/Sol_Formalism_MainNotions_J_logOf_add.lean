-- Prove2me | solution 1 for Formalism.MainNotions.J.logOf_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:02:26.243944+00:00
-- url     : https://prove2.me/submissions/c58d4a89-2bb0-40fe-b0ce-53d5bcde5feb

import Definitions.hex_4a.hex_25.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSt
import Definitions.hex_01.hex_ac.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSu
import Theorems.hex_72.hex_c5.Thm_Formalism_MainNotions_J_lg_pt
import Theorems.hex_e5.hex_02.Thm_Formalism_MainNotions_J_cc_l
import Theorems.hex_be.hex_f7.Thm_Formalism_MainNotions_J_hs_dg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open MvPowerSeries Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta NumberField
variable {p : ℕ} [Fact p.Prime] (g : G1 p) {σ τ : Type}
variable (i0 : K0 p →+* ℂ_[p]) (be : MvPowerSeries (Fin 2) (K0 p)) (ep : ℂ_[p])
namespace Formalism.MainNotions.J
theorem _root_.solution (hex : PowerSeries.constantCoeff g.ex = 0)
    (hinv : PowerSeries.subst g.ex g.l = PowerSeries.X) {x y : MvPowerSeries τ (K0 p)} {a b : MvPowerSeries τ ℂ_[p]}
    (hx : LogOf g i0 ep x a) (hy : LogOf g i0 ep y b) : LogOf g i0 ep (x + y) (g.add a b) := by
  obtain ⟨hx0, ha0, hx1⟩ := hx
  obtain ⟨hy0, hb0, hy1⟩ := hy
  have hc : PowerSeries.constantCoeff (PowerSeries.C ep * g.l) = 0 := by
    rw [map_mul, cc_l, mul_zero]
  have hla : constantCoeff (g.lg a) = 0 := PowerSeries.constantCoeff_subst_eq_zero ha0 _ (cc_l g)
  have hlb : constantCoeff (g.lg b) = 0 := PowerSeries.constantCoeff_subst_eq_zero hb0 _ (cc_l g)
  have hs : constantCoeff (g.lg a + g.lg b) = 0 := by rw [map_add, hla, hlb, add_zero]
  refine ⟨by rw [map_add, hx0, hy0, add_zero], ?_, ?_⟩
  · exact PowerSeries.constantCoeff_subst_eq_zero hs _ hex
  · rw [map_add, subst_add (hs_dg hc), hx1, hy1, G1.add, lg_pt g hex hinv hs, mul_add]
end Formalism.MainNotions.J
