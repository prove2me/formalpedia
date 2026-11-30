-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePE0.TendsS.fprod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:51:51.132624+00:00
-- url     : https://prove2.me/submissions/d4caa0f4-9fec-44d2-801d-65911e68b39a

import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_79.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum
import Theorems.hex_a2.hex_dd.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_pow
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod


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
namespace TendsS
theorem _root_.solution {ι : Type} (d : ι →₀ ℕ) {a : ℕ → ι → MvPowerSeries σ C} {A : ι → MvPowerSeries σ C}
    (ha : ∀ i, TendsS V (fun n => a n i) (A i)) :
    TendsS V (fun n => d.prod fun i e => a n i ^ e) (d.prod fun i e => A i ^ e) := by
  simp only [Finsupp.prod]
  exact TendsS.prod d.support (f := fun i n => a n i ^ d i) (F := fun i => A i ^ d i)
    (fun i _ => (ha i).pow (d i))
end TendsS
end Formalism.L2.FormalSeriesBounds.RowTiePE0
