-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NuRed.nu_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:57:39.444283+00:00
-- url     : https://prove2.me/submissions/ac22a109-2bf9-49cd-9caa-36a8f01ea9b8

import Mathlib
import Definitions.hex_6f.hex_4c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PullT
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_df.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerNuReductionCompat
import Theorems.hex_a9.hex_f6.Thm_GlobalTheory_CompanionTheory_NuRed_red_phiP
import Theorems.hex_0b.hex_e3.Thm_GlobalTheory_CompanionTheory_NuRed_nu_pt
import Theorems.hex_97.hex_f6.Thm_CrystallineSemistableComparison_Pb_Mid_phiP_cris
import Theorems.hex_55.hex_fa.Thm_CrystallineSemistableComparison_cr_square
import Theorems.hex_f0.hex_72.Thm_GlobalTheory_CompanionTheory_PerfFil_red_cris
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull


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
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NuRed
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace GlobalTheory.CompanionTheory.NuRed
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : CrystallineSemistableComparison.Res l K) {N : ℕ}
    (hT : Mid.TeichmullerCongruence r N) (M : Model l K) (n j : ℕ) (x : B.Hc (B.schFn M.p) (okToOC l K) true (n + 1) j),
    (redT r M (Nat.le_succ n)).pull j (Mid.nu r M (n + 1) j hT x) =
      Mid.nu r M n j hT (B.redHc (B.schFn M.p) (okToOC l K) true (Nat.le_succ n) j x) := by
  intro l _ K r N hT M n j x
  unfold Mid.nu Mid.nuMor B.redHc B.redMor redT
  exact cr_square (Mid.mOut r M (n + 1) hT) (redLm r M (Nat.le_succ n)) (redLc M (Nat.le_succ n)) (Mid.mOut r M n hT)
    (Mid.phiP_cris _ N) (B.red_cris _ (Nat.le_succ n)) (B.red_cris _ (Nat.le_succ n)) (Mid.phiP_cris _ N)
    (red_phiP (Nat.le_succ n) N) (nu_pt r hT _ (Nat.le_succ n)) j x
end GlobalTheory.CompanionTheory.NuRed
