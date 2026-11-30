-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.PartialDerivEval.constantCoeff_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:59:13.571396+00:00
-- url     : https://prove2.me/submissions/bea031f0-2732-4157-9525-0e6904f02e13

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Theorems.hex_3f.hex_44.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_add
import Theorems.hex_c8.hex_29.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_C
import Theorems.hex_28.hex_e1.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_const_ev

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
open Formalism.L2.FormalSeriesBounds.PartialDerivEval
variable {R : Type} [CommRing R] {d : ℕ}
variable {m n : ℕ} {a : Fin m → Pt R n d}
namespace Formalism.L2.FormalSeriesBounds.PartialDerivEval
theorem _root_.solution (ha : Z0 a) (f : PS R m d) : constantCoeff (ev a f) = constantCoeff f := by
  have h1 : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  conv_lhs => rw [h1]
  rw [ev_add ha, ev_C, map_add, constantCoeff_C, const_ev ha (by simp), add_zero]
end Formalism.L2.FormalSeriesBounds.PartialDerivEval
