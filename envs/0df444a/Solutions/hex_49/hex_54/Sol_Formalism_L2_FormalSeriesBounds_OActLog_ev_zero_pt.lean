-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.OActLog.ev_zero_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:47:36.528079+00:00
-- url     : https://prove2.me/submissions/1c9b8237-ec63-4094-a323-b1e541975a49

import Definitions.hex_54.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogSt
import Definitions.hex_2e.hex_82.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActLog
import Theorems.hex_42.hex_5c.Thm_Formalism_L2_FormalSeriesBounds_LogEx_pderiv_eval_single
import Theorems.hex_72.hex_94.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_constantCoeff_ev
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1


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
open Formalism.L2.FormalSeriesBounds.OActLog
open PartialDerivEval LogEx
variable {C : Type} [Field C] [CharZero C] {d : ℕ}
namespace Formalism.L2.FormalSeriesBounds.OActLog
theorem _root_.solution {n : ℕ} (g : PS C 1 d) : ev (n := n) ![(0 : Pt C n d)] g = MvPowerSeries.C (constantCoeff g) := by
  have h0 : ∀ j, constantCoeff ((0 : Pt C n d) j) = 0 := fun j => by simp
  apply pderiv.ext
  · intro q
    rw [pderiv_eval_single (0 : Pt C n d) h0 g q, pderiv_C]
    exact Finset.sum_eq_zero fun b _ => by simp
  · rw [constantCoeff_ev (z0_1 _ h0), constantCoeff_C]
end Formalism.L2.FormalSeriesBounds.OActLog
