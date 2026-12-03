-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.germIIM_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T04:02:32.564408+00:00
-- url     : https://prove2.me/submissions/d873cb53-f35b-4d11-82a4-1d8e211ef125

import Definitions.hex_6f.hex_30.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqDer
import Definitions.hex_41.hex_c0.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqM2
import Theorems.hex_6d.hex_c9.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqM_constant_zero_outer_points
import Theorems.hex_3d.hex_6f.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqM_integral_outer_points
import Theorems.hex_4b.hex_e0.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqM_constant_zero_second_axis
import Theorems.hex_fe.hex_af.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqM_integral_second_axis_points
import Theorems.hex_35.hex_89.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqM_hi1
import Theorems.hex_d5.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqM_hs1
import Theorems.hex_99.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sgP
import Theorems.hex_6b.hex_78.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_C_mul
import Theorems.hex_0c.hex_a8.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_add
import Theorems.hex_cd.hex_9f.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_ev
import Theorems.hex_a6.hex_52.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_neg
import Theorems.hex_dd.hex_1c.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_pderiv
import Theorems.hex_09.hex_f6.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_sum
import Theorems.hex_55.hex_91.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open PartialDerivEval
open RowTiePCEqM
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (Y : FBChart C V O dd) : GermIIMSt Y := by
  intro v hv
  have key : (∑ j : Fin dd, (∑ i : Fin dd, MvPowerSeries.C (v i) *
        ev (n := 2) ![pt C dd 0, 0] (pderiv C ((1 : Fin 2), i) (Y.B.G.F j))) * pderiv C ((0 : Fin 2), j) Y.h) +
        ev (n := 2) ![pt C dd 1] (Y.sgP v) =
      -(∑ i, MvPowerSeries.C (v i) * ev (n := 2) (![pt C dd 0, 0, pt C dd 1] : Fin 3 → Pt C 2 dd) (pderiv C ((1 : Fin 3), i) Y.B.ph1)) +
        -∑ i, MvPowerSeries.C (v i) * ev (n := 2) (![0, pt C dd 1] : Fin 2 → Pt C 2 dd) (pderiv C ((0 : Fin 2), i) Y.B.sy) := by
    rw [ev_sgP Y v _ (z0_pt 1)]
    simp only [hi1, hs1, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin dd))) (t := (Finset.univ : Finset (Fin dd)))]
    have e : ∀ i j, MvPowerSeries.C (v i) * ev (n := 2) ![pt C dd 0, 0] (pderiv C ((1 : Fin 2), i) (Y.B.G.F j)) *
        pderiv C ((0 : Fin 2), j) Y.h = MvPowerSeries.C (v i) * (pderiv C ((0 : Fin 2), j) Y.h *
          ev (n := 2) ![pt C dd 0, 0] (pderiv C ((1 : Fin 2), i) (Y.B.G.F j))) := fun i j => by ring
    simp only [e]
    ring
  rw [key]
  exact intS_add (intS_neg (intS_sum _ fun i _ => intS_C_mul (hv i) (intS_ev constant_zero_outer_points integral_outer_points (intS_pderiv Y.intPh1 _))))
    (intS_neg (intS_sum _ fun i _ => intS_C_mul (hv i) (intS_ev constant_zero_second_axis integral_second_axis_points (intS_pderiv Y.intSy _))))
end Formalism.L2.FormalSeriesBounds
