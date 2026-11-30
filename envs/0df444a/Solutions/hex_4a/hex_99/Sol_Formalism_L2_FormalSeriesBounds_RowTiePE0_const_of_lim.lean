-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePE0.const_of_lim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:54:19.907123+00:00
-- url     : https://prove2.me/submissions/7236beed-192f-460d-aa1d-03d4bc80f3f5

import Definitions.hex_79.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum
import Definitions.hex_51.hex_36.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieProj
import Definitions.hex_b8.hex_2e.Def_Formalism_LocalToGlobal_CharacterGerms_EndomorphismLimitIntegral
import Theorems.hex_fc.hex_be.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_unique
import Theorems.hex_2a.hex_a6.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_Tends_unique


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
open Formalism.L2.FormalSeriesBounds.RowTiePE0
open PartialDerivEval
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.RowTiePE0
theorem _root_.solution (Y : FBChart C V O dd) {a : ℕ → O} {e : Pt C 1 dd}
    (he : ∀ i, TendsS V (fun n => Y.B.A.act (a n) i) (e i)) (i : Fin dd) : constantCoeff (e i) = 0 := by
  have h := he i 0
  simp only [coeff_zero_eq_constantCoeff_apply, Y.B.A.const] at h
  exact h.unique (tends_const 0)
end Formalism.L2.FormalSeriesBounds.RowTiePE0
