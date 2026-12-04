-- Prove2me | solution 1 for CrystallineSemistableComparison.SH.red_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:52:30.961487+00:00
-- url     : https://prove2.me/submissions/86525b77-a52b-40a3-8560-b4752316f419

import Mathlib
import Definitions.hex_80.hex_8c.Def_P2M_SchFnPtTw_f300f6c82fe8
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_ac.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_RedGalBase
import Theorems.hex_4f.hex_81.Thm_CrystallineSemistableComparison_SH_phi_base
import Theorems.hex_c7.hex_1d.Thm_CrystallineSemistableComparison_PAlg_phi_cris
import Theorems.hex_55.hex_fa.Thm_CrystallineSemistableComparison_cr_square
import Theorems.hex_f0.hex_72.Thm_GlobalTheory_CompanionTheory_PerfFil_red_cris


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
namespace CrystallineSemistableComparison.SH
theorem _root_.solution (n j : ℕ) (x : Hc F κ true (n + 1) j) :
    redHc F κ true n.le_succ j (phiHc F κ (n + 1) j x) = phiHc F κ n j (redHc F κ true n.le_succ j x) := by
  unfold redHc phiHc redMor phiMorC
  exact cr_square (phiM F κ (n + 1)) (redM F κ true n) (redM F κ true n) (phiM F κ n) ((base l).phi_cris (n + 1))
    (red_cris _ n.le_succ) (red_cris _ n.le_succ) ((base l).phi_cris n) ((pdOk_frob _).red_acr n.le_succ) (phi_base F κ n) j x
end CrystallineSemistableComparison.SH
