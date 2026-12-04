-- Prove2me | solution 1 for CrystallineSemistableComparison.SH.red_gal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:56:57.041262+00:00
-- url     : https://prove2.me/submissions/0ea6dade-4bb2-4c54-b54b-c57eb9b6beff

import Mathlib
import Definitions.hex_80.hex_8c.Def_P2M_SchFnPtTw_f300f6c82fe8
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_ac.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_RedGalBase
import Theorems.hex_6a.hex_6d.Thm_CrystallineSemistableComparison_SH_base_base
import Theorems.hex_10.hex_f7.Thm_CrystallineSemistableComparison_SH_red_galBase
import Theorems.hex_7c.hex_17.Thm_CrystallineSemistableComparison_PAlg_galBase_cris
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
theorem _root_.solution (σ : Gal(PadicAlgCl l/K)) (hσ : ∀ x, galOC σ (κ x) = κ x) (k : Bool) (n j : ℕ) (x : Hc F κ k (n + 1) j) :
    redHc F κ k n.le_succ j (galHc F κ σ hσ k (n + 1) j x) = galHc F κ σ hσ k n j (redHc F κ k n.le_succ j x) := by
  unfold redHc galHc redMor galMorC
  exact cr_square (galM F κ σ hσ k (n + 1)) (redM F κ k n) (redM F κ k n) (galM F κ σ hσ k n) (galBase_cris σ (n + 1))
    (red_cris _ n.le_succ) (red_cris _ n.le_succ) (galBase_cris σ n) (red_galBase σ n)
    (base_base F (gal_κb κ σ hσ k (n + 1)) (red_κb κ k n.le_succ) (red_κb κ k n.le_succ) (gal_κb κ σ hσ k n)) j x
end CrystallineSemistableComparison.SH
