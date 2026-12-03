-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePCEqM.eval_outer_points_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T03:54:24.737725+00:00
-- url     : https://prove2.me/submissions/965bf295-f063-4f20-8e68-0925bd2c2166

import Definitions.hex_6f.hex_30.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqDer
import Definitions.hex_41.hex_c0.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqM2
import Theorems.hex_6d.hex_c9.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqM_constant_zero_outer_points
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_1e.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_X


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
open PartialDerivEval
open Formalism.L2.FormalSeriesBounds.RowTiePCEqM
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.RowTiePCEqM
theorem _root_.solution (j : Fin dd) : ev (n := 2) ((![pt C dd 0, 0, pt C dd 1] : Fin 3 → Pt C 2 dd)) (pt C (n := 3) dd 0 j) = pt C dd 0 j := by
  rw [show (pt C (n := 3) dd 0 j) = X ((0 : Fin 3), j) from rfl, ev_X constant_zero_outer_points]; rfl
end Formalism.L2.FormalSeriesBounds.RowTiePCEqM
