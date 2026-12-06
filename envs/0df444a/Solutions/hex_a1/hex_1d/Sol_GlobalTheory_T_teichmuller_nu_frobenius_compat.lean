-- Prove2me | solution 1 for GlobalTheory.T.teichmuller_nu_frobenius_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:02:56.026373+00:00
-- url     : https://prove2.me/submissions/3ec6a4a8-4fc6-4d31-baef-2910632ef190

import Mathlib
import Definitions.hex_da.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerNuFrobeniusCompat
import Definitions.hex_6f.hex_4c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PullT
import Definitions.hex_4c.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerNuFrobeniusCompatStatement
import Theorems.hex_3e.hex_d1.Thm_GlobalTheory_CompanionTheory_NuPhi_nu_phi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : CrystallineSemistableComparison.Res l K) {N : ℕ} (hT : Mid.TeichmullerCongruence r N) (M : Model l K) (n j : ℕ) (x : B.Hc (B.schFn M.p) (okToOC l K) true n j), Mid.nu r M n j hT (B.phiHc (B.schFn M.p) (okToOC l K) n j x) = phiM r M n j (Mid.nu r M n j hT x) := by
  first | exact @GlobalTheory.CompanionTheory.NuPhi.nu_phi | exact GlobalTheory.CompanionTheory.NuPhi.nu_phi | (intros; apply GlobalTheory.CompanionTheory.NuPhi.nu_phi <;> assumption)
end _root_.GlobalTheory.T
