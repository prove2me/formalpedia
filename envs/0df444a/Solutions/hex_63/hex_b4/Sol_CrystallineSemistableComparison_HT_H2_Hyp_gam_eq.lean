-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.H2.Hyp.gam_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:45:25.583479+00:00
-- url     : https://prove2.me/submissions/f3c804f6-f91c-49d5-9707-13854f915abf

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_14.hex_05.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedPullPd
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_da.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_Same
import Definitions.hex_83.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullRId
import Definitions.hex_df.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CompId
import Theorems.hex_7a.hex_e9.Thm_CrystallineSemistableComparison_HT_H2_down
import Theorems.hex_c5.hex_13.Thm_CrystallineSemistableComparison_HT_H2_ACo_hom
import Theorems.hex_26.hex_35.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_unique
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_53.hex_f3.Thm_GroundTheory_PAdicHodge_IsAdicSum_unique
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.H2
open Pb
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {Y : CB l K}
variable (S : ∀ m, Lv Y (m + 1))
variable {S}
open CrystallineSemistableComparison.HT.H2.Hyp
variable (H : Hyp S) {M : Model l K} (hM : M.Sm)
include H hM
namespace CrystallineSemistableComparison.HT.H2.Hyp
theorem _root_.solution {r j m : ℕ} (hm : r ≤ m) {x : Y.Fam M r j} (hx : CB.Comp x) {w : HG ((S m).QB M) r j} (hw : (S m).Rho x w) :
    gam S x = coL (S m) M r j w := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [gam, dif_pos ⟨w, hw⟩]
    exact congrArg _ ((H.ex.ex (S r) M hM r j r.lt_succ_self x hx).unique (Exists.choose_spec ⟨w, hw⟩) hw)
  | succ m hm ih =>
    obtain ⟨w', h1, h2⟩ := down H.co H.hom H.mu H.form (H.dn m).some hM (Nat.lt_succ_of_le hm) x w hw
    exact (ih h1).trans h2
end CrystallineSemistableComparison.HT.H2.Hyp
