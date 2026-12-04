-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.homS_good_of_inclHM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:52:36.158385+00:00
-- url     : https://prove2.me/submissions/a1de530e-11e3-4823-abf0-5320f6ac15c0

import Mathlib
import Definitions.hex_b5.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_GaloisCupProducts_HomLevGood
import Definitions.hex_30.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InclRedM
import Definitions.hex_df.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DPullCEqZero
import Definitions.hex_86.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_GaloisCupProducts_HomSGood
import Theorems.hex_7c.hex_a3.Thm_CrystallineSemistableComparison_Pb_Kap_bMap_incl
import Theorems.hex_fd.hex_e9.Thm_CrystallineSemistableComparison_Pb_incl_redM
import Theorems.hex_b9.hex_40.Thm_CrystallineSemistableComparison_Pb_ts_le
import Theorems.hex_ae.hex_d1.Thm_GlobalTheory_CompanionTheory_MuThick_muB_incl
import Theorems.hex_65.hex_83.Thm_GlobalTheory_CompanionTheory_RedPull_incl_redM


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
set_option linter.unusedVariables false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable {m : ℕ} {L : Lev (per l K) m} (hL : L.Good) (M : Model l K) {s s' : ℕ} (h : s ≤ s')
  (hQ : ∀ T, QB L M s T → QA L M s (((nmB M hL).mor 0).obj T))
  (hQ' : ∀ T, QB L M s' T → QA L M s' (((nmB M hL).mor 0).obj T))
  (rH : ∀ n j, M.Hc false n j →ₛₗ[L.lam] HM (QA L M s) none ((l : L.A) ^ n) j)
  (rH' : ∀ n j, M.Hc false n j →ₛₗ[L.lam] HM (QA L M s') none ((l : L.A) ^ n) j)
namespace CrystallineSemistableComparison.Pb.Kap
theorem _root_.solution (hr : ∀ n j x, inclHM M h n j (rH' n j x) = rH n j x) :
    (homS hL M h hQ hQ' rH rH').Good where
  ℓ := rfl
  lam c := rfl
  ι a := rfl
  o k := rfl
  tS n j x := rfl
  r n j x := hr n j x
  red n j z := GlobalTheory.CompanionTheory.RedPull.incl_redM (ts_le L.γ M.p l h {⊤}) none ((l : L.A) ^ n) j z
  b j z := bMap_incl hL M h hQ hQ' j z
  μ j v := GlobalTheory.CompanionTheory.MuThick.muB_incl L.γB M.q 1 s s' {⊤} (ts_le L.γB M.q 1 h {⊤}) j v
end CrystallineSemistableComparison.Pb.Kap
