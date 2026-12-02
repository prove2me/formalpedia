-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.OActSelf.cc_dh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:03:29.318814+00:00
-- url     : https://prove2.me/submissions/2bdb53ba-5f2e-4ddc-a38f-0f5654921192

import Definitions.hex_05.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOAct
import Definitions.hex_a9.hex_6f.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelf
import Definitions.hex_c2.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSelf
import Theorems.hex_90.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_LogEx_constant_zero_zero_point
import Theorems.hex_21.hex_be.Thm_Formalism_L2_FormalSeriesBounds_LogEx_sum_d_pt_self
import Theorems.hex_72.hex_94.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_constantCoeff_ev
import Theorems.hex_d7.hex_0b.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_pderiv_eval_pair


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
open Formalism.L2.FormalSeriesBounds.OActSelf
open PartialDerivEval LogEx OActLog OActSg OAct
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.OActSelf
theorem _root_.solution (Y : FBChart C V O dd) (i : Fin dd) : constantCoeff (pderiv C ((1 : Fin 2), i) Y.h) = 0 := by
  have hZ : Z0 (![0, pt C dd 0] : Fin 2 → Pt C 1 dd) := constant_zero_zero_point (pt C dd 0) (coordinate_point_constantCoeff 0)
  have h0 := congrArg (pderiv C ((0 : Fin 1), i)) Y.gauge.ax0
  rw [pderiv_eval_pair hZ, map_zero] at h0
  rw [Finset.sum_eq_zero (fun j _ => by
      rw [show ((![0, pt C dd 0] : Fin 2 → Pt C 1 dd) 0 j) = 0 from rfl, map_zero, mul_zero]), zero_add] at h0
  rw [show (∑ j, ev (n := 1) ![0, pt C dd 0] (pderiv C ((1 : Fin 2), j) Y.h) *
      pderiv C ((0 : Fin 1), i) ((![0, pt C dd 0] : Fin 2 → Pt C 1 dd) 1 j)) =
      ∑ j, ev (n := 1) ![0, pt C dd 0] (pderiv C ((1 : Fin 2), j) Y.h) * pderiv C ((0 : Fin 1), i) (pt C dd 0 j) from rfl,
    sum_d_pt_self] at h0
  have h1 := congrArg constantCoeff h0
  rwa [constantCoeff_ev hZ, map_zero] at h1
end Formalism.L2.FormalSeriesBounds.OActSelf
