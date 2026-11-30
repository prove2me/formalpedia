-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.LogEx.NF_J
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:37:08.891042+00:00
-- url     : https://prove2.me/submissions/f620173e-b642-4878-bab7-ab84febc2e67

import Definitions.hex_6a.hex_0a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogExSt
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_cf.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_PoincEx
import Definitions.hex_54.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogSt
import Theorems.hex_b1.hex_ae.Thm_Formalism_L2_FormalSeriesBounds_LogEx_NN_MM
import Theorems.hex_e6.hex_3c.Thm_Formalism_L2_FormalSeriesBounds_LogEx_MM_NN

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
theorem _root_.solution {n : Fin 2} (J : Matrix (Fin d) (Fin d) (PS C 2 d))
    (hJ : (evR G.F G.const).mapMatrix (MM G) = J * (evR (pt C d n) (coordinate_point_constantCoeff n)).mapMatrix (MM G)) :
    (evR G.F G.const).mapMatrix (NN G) * J = (evR (pt C d n) (coordinate_point_constantCoeff n)).mapMatrix (NN G) := by
  calc (evR G.F G.const).mapMatrix (NN G) * J
      = (evR G.F G.const).mapMatrix (NN G) * J *
          ((evR (pt C d n) (coordinate_point_constantCoeff n)).mapMatrix (MM G) * (evR (pt C d n) (coordinate_point_constantCoeff n)).mapMatrix (NN G)) := by
        rw [← map_mul, MM_NN, map_one, Matrix.mul_one]
    _ = (evR G.F G.const).mapMatrix (NN G) * (evR G.F G.const).mapMatrix (MM G) *
          (evR (pt C d n) (coordinate_point_constantCoeff n)).mapMatrix (NN G) := by
        rw [hJ]; simp only [Matrix.mul_assoc]
    _ = (evR (pt C d n) (coordinate_point_constantCoeff n)).mapMatrix (NN G) := by
        rw [← map_mul, NN_MM, map_one, Matrix.one_mul]
end Formalism.L2.FormalSeriesBounds.LogEx
