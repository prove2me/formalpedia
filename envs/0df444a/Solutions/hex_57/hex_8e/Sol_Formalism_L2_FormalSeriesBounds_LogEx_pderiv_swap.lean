-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.LogEx.pderiv_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:41:24.917345+00:00
-- url     : https://prove2.me/submissions/8c23cb95-ec9a-4513-851c-0aa76afaf7da

import Definitions.hex_6a.hex_0a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogExSt
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_cf.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_PoincEx
import Definitions.hex_54.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogSt
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_d7.hex_0b.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_pderiv_eval_pair
import Theorems.hex_59.hex_fb.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pp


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
theorem _root_.solution (j l : Fin d) :
    ev (n := 2) ![pt C d 1, pt C d 0] (pderiv C ((1 : Fin 2), l) (G.F j)) = pderiv C ((0 : Fin 2), l) (G.F j) := by
  have h := congrArg (pderiv C ((0 : Fin 2), l)) (G.comm j)
  rw [pderiv_eval_pair (z0_pp 1 0)] at h
  rw [← h, Finset.sum_eq_zero (fun c _ => by
      rw [show ((![pt C d 1, pt C d 0] : Fin 2 → Pt C 2 d) 0 c) = X ((1 : Fin 2), c) from rfl,
        pderiv_X_of_ne (by simp), mul_zero]), zero_add, Finset.sum_eq_single l]
  · rw [show ((![pt C d 1, pt C d 0] : Fin 2 → Pt C 2 d) 1 l) = X ((0 : Fin 2), l) from rfl, pderiv_X_self, mul_one]
  · intro c _ hc
    rw [show ((![pt C d 1, pt C d 0] : Fin 2 → Pt C 2 d) 1 c) = X ((0 : Fin 2), c) from rfl,
      pderiv_X_of_ne (by simp [hc]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ l) h
end Formalism.L2.FormalSeriesBounds.LogEx
