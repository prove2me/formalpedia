-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.LogEx.NN_cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:20:04.347144+00:00
-- url     : https://prove2.me/submissions/0d94f9c1-d6b3-4f0b-96b2-ce06a7e35762

import Definitions.hex_6a.hex_0a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogExSt
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_cf.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_PoincEx
import Definitions.hex_54.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogSt
import Theorems.hex_7b.hex_b9.Thm_Formalism_L2_FormalSeriesBounds_LogEx_MM_cc
import Theorems.hex_b1.hex_ae.Thm_Formalism_L2_FormalSeriesBounds_LogEx_NN_MM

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
theorem _root_.solution : (constantCoeff : PS C 1 d →+* C).mapMatrix (NN G) = 1 := by
  have h := congrArg (constantCoeff : PS C 1 d →+* C).mapMatrix (NN_MM G)
  rwa [map_mul, MM_cc, mul_one, map_one] at h
end Formalism.L2.FormalSeriesBounds.LogEx
