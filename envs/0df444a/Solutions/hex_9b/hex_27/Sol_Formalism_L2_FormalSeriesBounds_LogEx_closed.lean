-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.LogEx.closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:03:12.092945+00:00
-- url     : https://prove2.me/submissions/65d47bb6-fa97-4b5d-91d3-3eab6fff7314

import Definitions.hex_6a.hex_0a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogExSt
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_cf.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_PoincEx
import Definitions.hex_54.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogSt
import Theorems.hex_b5.hex_7a.Thm_P2M_Formalism_L2_FormalSeriesBounds_LogEx_pderiv_comm__eaf103f11d58
import Theorems.hex_83.hex_9b.Thm_Formalism_L2_FormalSeriesBounds_LogEx_constant_zero_first_zero
import Theorems.hex_da.hex_c8.Thm_Formalism_L2_FormalSeriesBounds_LogEx_I1
import Theorems.hex_a7.hex_f4.Thm_Formalism_L2_FormalSeriesBounds_LogEx_I2
import Theorems.hex_42.hex_5c.Thm_Formalism_L2_FormalSeriesBounds_LogEx_pderiv_eval_single
import Theorems.hex_87.hex_76.Thm_Formalism_L2_FormalSeriesBounds_LogEx_sum_d_pt_other
import Theorems.hex_b4.hex_64.Thm_Formalism_L2_FormalSeriesBounds_LogEx_eval_group_law_at_zero
import Theorems.hex_e8.hex_dd.Thm_Formalism_L2_FormalSeriesBounds_LogEx_log_jacobian_at_zero
import Theorems.hex_5f.hex_82.Thm_Formalism_L2_FormalSeriesBounds_LogEx_sumJx0
import Theorems.hex_02.hex_98.Thm_P2M_Formalism_L2_FormalSeriesBounds_LogEx_sumJx0__d0615366c006
import Theorems.hex_02.hex_25.Thm_Formalism_L2_FormalSeriesBounds_LogEx_vec_cancel
import Theorems.hex_3f.hex_44.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_add
import Theorems.hex_69.hex_19.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_mul
import Theorems.hex_13.hex_7f.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sum
import Theorems.hex_ac.hex_76.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.LogEx
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries PartialDerivEval
variable {C : Type} [Field C] [CharZero C] {d : ℕ} (G : FGLaw C d)
namespace Formalism.L2.FormalSeriesBounds.LogEx
theorem _root_.solution (i l a : Fin d) :
    pderiv C ((0 : Fin 1), l) (NN G i a) = pderiv C ((0 : Fin 1), a) (NN G i l) := by
  have key : ∀ k, ∑ c, Mm G c k * pderiv C ((0 : Fin 1), l) (NN G i c) =
      ∑ c, Mm G c k * pderiv C ((0 : Fin 1), c) (NN G i l) := by
    intro k
    have D1 := congrArg (fun g => ev (n := 1) ![pt C d 0, 0] (pderiv C ((0 : Fin 2), l) g)) (I1 G i k)
    have D2 := congrArg (fun g => ev (n := 1) ![pt C d 0, 0] (pderiv C ((1 : Fin 2), k) g)) (I2 G i l)
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, pderiv_eval_single G.F G.const,
      pderiv_eval_single (pt C d 1) (coordinate_point_constantCoeff 1), pderiv_eval_single (pt C d 0) (coordinate_point_constantCoeff 0),
      sum_d_pt_other (1 : Fin 2) 0 (by decide), sum_d_pt_other (0 : Fin 2) 1 (by decide),
      pderiv_comm' ((0 : Fin 2), l) ((1 : Fin 2), k)] at D1 D2
    simp only [ev_sum constant_zero_first_zero, ev_add constant_zero_first_zero, ev_mul constant_zero_first_zero, ev_zero constant_zero_first_zero, eval_group_law_at_zero G, log_jacobian_at_zero G, Finset.sum_add_distrib,
      sumJx0 G, sumJx0' G] at D1 D2
    have e : ∑ c, Mm G c k * pderiv C ((0 : Fin 1), c) (NN G i l) =
        ∑ c, pderiv C ((0 : Fin 1), c) (NN G i l) * Mm G c k :=
      Finset.sum_congr rfl fun c _ => mul_comm _ _
    rw [e]
    linear_combination D1 - D2
  calc pderiv C ((0 : Fin 1), l) (NN G i a)
      = ∑ k, (∑ c, Mm G c k * pderiv C ((0 : Fin 1), l) (NN G i c)) * NN G k a :=
        (vec_cancel G (fun c => pderiv C ((0 : Fin 1), l) (NN G i c)) a).symm
    _ = ∑ k, (∑ c, Mm G c k * pderiv C ((0 : Fin 1), c) (NN G i l)) * NN G k a :=
        Finset.sum_congr rfl fun k _ => by rw [key k]
    _ = pderiv C ((0 : Fin 1), a) (NN G i l) := vec_cancel G (fun c => pderiv C ((0 : Fin 1), c) (NN G i l)) a
end Formalism.L2.FormalSeriesBounds.LogEx
