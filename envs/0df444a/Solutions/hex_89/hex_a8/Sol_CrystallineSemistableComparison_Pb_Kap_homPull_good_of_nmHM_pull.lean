-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.homPull_good_of_nmHM_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:19:18.316709+00:00
-- url     : https://prove2.me/submissions/3dfb730c-7d08-4207-8efc-8f677d9002c5

import Mathlib
import Definitions.hex_2e.hex_5c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_GaloisCupProducts_NmHONmPullBBMap
import Definitions.hex_03.hex_3b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_GaloisCupProducts_HomPullRHofGood
import Theorems.hex_8f.hex_99.Thm_CrystallineSemistableComparison_Pb_Kap_nmHO_nmPullB_bMap
import Theorems.hex_1f.hex_67.Thm_CrystallineSemistableComparison_Pb_nmHM_redM
import Theorems.hex_79.hex_2a.Thm_CrystallineSemistableComparison_Pb_nm_muB
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_CompanionTheory_RedPull_nmHM_redM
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
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable {m : ℕ} {L : Lev (per l K) m} (hL : L.Good) {M N : Model l K} (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p) (s : ℕ)
  (hQN : ∀ T, QB L N s T → QA L N s (((nmB N hL).mor 0).obj T))
  (hQM : ∀ T, QB L M s T → QA L M s (((nmB M hL).mor 0).obj T))
  (rHN : ∀ n j, N.Hc false n j →ₛₗ[L.lam] HM (QA L N s) none ((l : L.A) ^ n) j)
  (rHM : ∀ n j, M.Hc false n j →ₛₗ[L.lam] HM (QA L M s) none ((l : L.A) ^ n) j)
namespace CrystallineSemistableComparison.Pb.Kap
theorem _root_.solution
    (hr : ∀ n j x, nmHM (nmPullA L u hu) l s none n j (rHN n j x) =
      rHM n j (B.pullHc (okToOC l K) (B.schMap u hu) false n j x)) :
    (homPull hL u hu s hQN hQM rHN rHM).Good where
  ℓ := rfl
  lam _ := rfl
  ι _ := rfl
  o _ := rfl
  tS n j x := ((Model.pullH u hu false j).comm n x).symm
  r n j x := hr n j x
  red n j z := nmHM_redM _ l s none n j z
  b j z := nmHO_nmPullB_bMap hL u hu s hQN hQM j z
  μ j v := nm_muB (nmPullB L u hu) (Model.genMap_q u hu) 1 s (fun _ => rfl) j v
end CrystallineSemistableComparison.Pb.Kap
