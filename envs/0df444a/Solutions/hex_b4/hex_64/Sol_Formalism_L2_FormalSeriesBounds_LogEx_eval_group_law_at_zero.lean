-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.LogEx.eval_group_law_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:49:33.553468+00:00
-- url     : https://prove2.me/submissions/e9ba965f-23cf-44a6-8309-4ba9862c9371

import Definitions.hex_6a.hex_0a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogExSt
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_cf.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_PoincEx
import Definitions.hex_54.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogSt
import Theorems.hex_c4.hex_4a.Thm_Formalism_L2_FormalSeriesBounds_LogEx_eval_eval_single
import Theorems.hex_7e.hex_80.Thm_Formalism_L2_FormalSeriesBounds_LogEx_ev_self1
import Theorems.hex_a1.hex_40.Thm_Formalism_L2_FormalSeriesBounds_LogEx_group_law_zero_right
import Theorems.hex_83.hex_9b.Thm_Formalism_L2_FormalSeriesBounds_LogEx_constant_zero_first_zero
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1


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
theorem _root_.solution (h : PS C 1 d) : ev (n := 1) ![pt C d 0, 0] (ev (n := 2) ![G.F] h) = h := by
  rw [eval_eval_single (z0_1 G.F G.const) constant_zero_first_zero (a' := pt C d 0) (fun b => group_law_zero_right G (pt C d 0) (coordinate_point_constantCoeff 0) b), ev_self1]
end Formalism.L2.FormalSeriesBounds.LogEx
