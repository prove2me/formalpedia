-- Prove2me | solution 1 for GlobalTheory.NabCol.fo_of_zero
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T15:15:17.350804+00:00
-- url     : https://prove2.me/submissions/07411dd4-280c-4b87-9d34-1c7c03460666

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_bb.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_InvariantDerivationsCommuteFormalConnection
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_84.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumSupportRename
import Theorems.hex_d5.hex_4a.Thm_GlobalTheory_FormalLog_CZ_cons
import Theorems.hex_45.hex_06.Thm_GlobalTheory_FormalLog_CZ_nil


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
open MvPowerSeries Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing GlobalTheory.PowGerm
open GlobalTheory GlobalTheory.NabCol
variable {ι β : Type}
namespace GlobalTheory.NabCol
theorem _root_.solution (D : ι → β → β) (L : List ι) (m : ι →₀ ℕ) (hm : ∀ a ∈ L, m a = 0) (x : β) : fo D L m x = x := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    show (D a)^[m a] (fo D L m x) = x
    rw [hm a (by simp), ih (fun b hb => hm b (by simp [hb]))]
    rfl
end GlobalTheory.NabCol
