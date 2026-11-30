-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePE0.ord_one_of_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:19:25.884198+00:00
-- url     : https://prove2.me/submissions/e44e4410-bf8b-4d54-9b1a-9281d8af152a

import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_79.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum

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
variable {C : Type} [Field C] {V : VF C} {σ : Type}
namespace Formalism.L2.FormalSeriesBounds.RowTiePE0
theorem _root_.solution {f : MvPowerSeries σ C} (hf : constantCoeff f = 0) : Ord 1 f := by
  intro μ hμ
  have h0 : μ = 0 := by
    have hd : Finsupp.degree μ = 0 := by omega
    exact (Finsupp.degree_eq_zero_iff μ).mp hd
  subst h0
  first
  | (rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hf)
  | simpa using hf
end Formalism.L2.FormalSeriesBounds.RowTiePE0
