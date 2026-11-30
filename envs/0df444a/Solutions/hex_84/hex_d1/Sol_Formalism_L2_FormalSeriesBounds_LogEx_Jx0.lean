-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.LogEx.Jx0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:30:10.323957+00:00
-- url     : https://prove2.me/submissions/56834108-1e4e-4828-a1f3-cad10de0ee8f

import Definitions.hex_6a.hex_0a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogExSt
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_cf.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_PoincEx
import Definitions.hex_54.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogSt
import Theorems.hex_a1.hex_40.Thm_Formalism_L2_FormalSeriesBounds_LogEx_group_law_zero_right
import Theorems.hex_83.hex_9b.Thm_Formalism_L2_FormalSeriesBounds_LogEx_constant_zero_first_zero
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_d7.hex_0b.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_pderiv_eval_pair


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
theorem _root_.solution (b l : Fin d) :
    ev (n := 1) ![pt C d 0, 0] (pderiv C ((0 : Fin 2), l) (G.F b)) = if b = l then 1 else 0 := by
  have h := congrArg (pderiv C ((0 : Fin 1), l)) (group_law_zero_right G (pt C d 0) (coordinate_point_constantCoeff 0) b)
  rw [pderiv_eval_pair constant_zero_first_zero] at h
  have z : ∑ c, ev (n := 1) ![pt C d 0, 0] (pderiv C ((1 : Fin 2), c) (G.F b)) *
      pderiv C ((0 : Fin 1), l) ((![pt C d 0, 0] : Fin 2 → Pt C 1 d) 1 c) = 0 :=
    Finset.sum_eq_zero fun c _ => by
      rw [show ((![pt C d 0, 0] : Fin 2 → Pt C 1 d) 1 c) = 0 from rfl, map_zero, mul_zero]
  rw [z, add_zero, Finset.sum_eq_single l] at h
  · rw [show ((![pt C d 0, 0] : Fin 2 → Pt C 1 d) 0 l) = X ((0 : Fin 1), l) from rfl, pderiv_X_self,
      mul_one] at h
    rw [h]
    by_cases hbl : b = l
    · subst hbl; rw [if_pos rfl]; exact pderiv_X_self
    · rw [if_neg hbl]; exact pderiv_X_of_ne (by simp [hbl])
  · intro c _ hc
    rw [show ((![pt C d 0, 0] : Fin 2 → Pt C 1 d) 0 c) = X ((0 : Fin 1), c) from rfl,
      pderiv_X_of_ne (by simp [hc]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ l) h
end Formalism.L2.FormalSeriesBounds.LogEx
