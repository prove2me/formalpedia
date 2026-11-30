-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.LogEx.group_law_jacobian_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:19:06.655525+00:00
-- url     : https://prove2.me/submissions/9e21747b-6517-4f30-89ab-63f3bb7d92be

import Definitions.hex_6a.hex_0a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogExSt
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_cf.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_PoincEx
import Definitions.hex_54.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogSt
import Theorems.hex_f3.hex_29.Thm_Formalism_L2_FormalSeriesBounds_LogEx_invar2
import Theorems.hex_3c.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_LogEx_evR_apply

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
theorem _root_.solution : (evR G.F G.const).mapMatrix (MM G) = Jx G * (evR (pt C d 0) (coordinate_point_constantCoeff 0)).mapMatrix (MM G) := by
  refine Matrix.ext fun i k => ?_
  rw [Matrix.mul_apply]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, MM, Jx, Matrix.of_apply, evR_apply]
  exact invar2 G i k
end Formalism.L2.FormalSeriesBounds.LogEx
