-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.OActLog.add_zero_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:21:18.397247+00:00
-- url     : https://prove2.me/submissions/1a0cb20d-2c6b-4bdf-94f1-b46f2b422f2d

import Definitions.hex_54.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogSt
import Definitions.hex_2e.hex_82.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActLog
import Theorems.hex_49.hex_54.Thm_Formalism_L2_FormalSeriesBounds_OActLog_ev_zero_pt
import Theorems.hex_e8.hex_c6.Thm_Formalism_L2_FormalSeriesBounds_OActLog_cc_pderiv
import Theorems.hex_83.hex_9b.Thm_Formalism_L2_FormalSeriesBounds_LogEx_constant_zero_first_zero
import Theorems.hex_c4.hex_4a.Thm_Formalism_L2_FormalSeriesBounds_LogEx_eval_eval_single
import Theorems.hex_b4.hex_64.Thm_Formalism_L2_FormalSeriesBounds_LogEx_eval_group_law_at_zero
import Theorems.hex_e8.hex_dd.Thm_Formalism_L2_FormalSeriesBounds_LogEx_log_jacobian_at_zero
import Theorems.hex_42.hex_5c.Thm_Formalism_L2_FormalSeriesBounds_LogEx_pderiv_eval_single
import Theorems.hex_87.hex_76.Thm_Formalism_L2_FormalSeriesBounds_LogEx_sum_d_pt_other
import Theorems.hex_21.hex_be.Thm_Formalism_L2_FormalSeriesBounds_LogEx_sum_d_pt_self
import Theorems.hex_02.hex_25.Thm_Formalism_L2_FormalSeriesBounds_LogEx_vec_cancel
import Theorems.hex_1e.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_X
import Theorems.hex_69.hex_19.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_mul
import Theorems.hex_13.hex_7f.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sum
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1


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
open Formalism.L2.FormalSeriesBounds.OActLog
open PartialDerivEval LogEx
variable {C : Type} [Field C] [CharZero C] {d : ℕ}
namespace Formalism.L2.FormalSeriesBounds.OActLog
theorem _root_.solution (G : FGLaw C d) (Q : PS C 1 d)
    (hQ : ev (n := 2) ![G.F] Q = ev (n := 2) ![pt C d 0] Q + ev (n := 2) ![pt C d 1] Q)
    (hlin : ∀ k, coeff (Finsupp.single ((0 : Fin 1), k) 1) Q = 0) (hc : constantCoeff Q = 0) : Q = 0 := by
  have hrow : ∀ k, ∑ b, Mm G b k * pderiv C ((0 : Fin 1), b) Q = 0 := by
    intro k
    have D := congrArg (fun g => ev (n := 1) ![pt C d 0, 0] (pderiv C ((1 : Fin 2), k) g)) hQ
    simp only [map_add, pderiv_eval_single G.F G.const, pderiv_eval_single (pt C d 0) (coordinate_point_constantCoeff 0), pderiv_eval_single (pt C d 1) (coordinate_point_constantCoeff 1),
      sum_d_pt_other (0 : Fin 2) 1 (by decide), sum_d_pt_self, zero_add] at D
    rw [ev_sum constant_zero_first_zero] at D
    simp only [ev_mul constant_zero_first_zero, eval_group_law_at_zero G, log_jacobian_at_zero G] at D
    rw [eval_eval_single (z0_1 (pt C d 1) (coordinate_point_constantCoeff 1)) constant_zero_first_zero (a' := (0 : Pt C 1 d)) (fun j => ev_X constant_zero_first_zero 1 j), ev_zero_pt,
      cc_pderiv, hlin k, map_zero] at D
    rw [← D]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hd : ∀ b, pderiv C ((0 : Fin 1), b) Q = 0 := by
    intro b
    rw [← vec_cancel G (fun c => pderiv C ((0 : Fin 1), c) Q) b]
    exact Finset.sum_eq_zero fun k _ => by rw [hrow k, zero_mul]
  apply pderiv.ext
  · intro q
    obtain ⟨q1, q2⟩ := q
    fin_cases q1
    rw [map_zero]
    exact hd q2
  · rw [hc, map_zero]
end Formalism.L2.FormalSeriesBounds.OActLog
