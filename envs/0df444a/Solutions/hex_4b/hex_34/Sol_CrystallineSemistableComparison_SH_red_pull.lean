-- Prove2me | solution 1 for CrystallineSemistableComparison.SH.red_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:59:27.345457+00:00
-- url     : https://prove2.me/submissions/e4cb4648-b686-45fc-92d0-47de121cdd0b

import Mathlib
import Definitions.hex_80.hex_8c.Def_P2M_SchFnPtTw_f300f6c82fe8
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_ac.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_RedGalBase
import Theorems.hex_44.hex_ab.Thm_CrystallineSemistableComparison_SH_base_map
import Theorems.hex_a9.hex_c1.Thm_CrystallineSemistableComparison_SH_idc
import Theorems.hex_55.hex_fa.Thm_CrystallineSemistableComparison_cr_square
import Theorems.hex_f0.hex_72.Thm_GlobalTheory_CompanionTheory_PerfFil_red_cris
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison
open CrystallineSemistableComparison.SH
open B PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l)
variable {F} {F' : Fn O}
namespace CrystallineSemistableComparison.SH
theorem _root_.solution (u : Fn.Map F F') (k : Bool) (n j : ℕ) (x : Hc F' κ k (n + 1) j) :
    redHc F κ k n.le_succ j (pullHc κ u k (n + 1) j x) = pullHc κ u k n j (redHc F' κ k n.le_succ j x) := by
  unfold redHc pullHc redMor pullMorC
  exact cr_square (pullM κ u k (n + 1)) (redM F κ k n) (redM F' κ k n) (pullM κ u k n) (idc _)
    (red_cris _ n.le_succ) (red_cris _ n.le_succ) (idc _) (fun r => (idc ((base l).red n.le_succ) r).symm)
    (base_map u (red_κb κ k n.le_succ)) j x
end CrystallineSemistableComparison.SH
