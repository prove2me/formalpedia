-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.LogEx.I2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:48:42.079019+00:00
-- url     : https://prove2.me/submissions/7d66e5cc-b990-4823-b3ee-f4ff88f71628

import Definitions.hex_6a.hex_0a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogExSt
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_cf.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_PoincEx
import Definitions.hex_54.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogSt
import Theorems.hex_3c.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_LogEx_evR_apply
import Theorems.hex_7a.hex_bb.Thm_Formalism_L2_FormalSeriesBounds_LogEx_group_law_jacobian_factor
import Theorems.hex_6e.hex_49.Thm_Formalism_L2_FormalSeriesBounds_LogEx_NF_J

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
theorem _root_.solution (i k : Fin d) :
    ∑ a, ev (n := 2) ![G.F] (NN G i a) * pderiv C ((0 : Fin 2), k) (G.F a) = ev (n := 2) ![pt C d 0] (NN G i k) := by
  have h := congrFun (congrFun (NF_J G (n := 0) (Jx G) (group_law_jacobian_factor G)) i) k
  rw [Matrix.mul_apply] at h
  simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Jx, Matrix.of_apply, evR_apply] using h
end Formalism.L2.FormalSeriesBounds.LogEx
