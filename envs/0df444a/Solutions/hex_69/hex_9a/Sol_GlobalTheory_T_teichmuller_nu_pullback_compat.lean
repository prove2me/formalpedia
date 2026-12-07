-- Prove2me | solution 1 for GlobalTheory.T.teichmuller_nu_pullback_compat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T02:29:46.888508+00:00
-- url     : https://prove2.me/submissions/0f2be1bd-ba0a-4d34-b461-e1b2c38c6fe9

import Mathlib
import Definitions.hex_f1.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerNuPullbackCompat
import Definitions.hex_6f.hex_4c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PullT
import Definitions.hex_3f.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerNuPullbackCompatStatement
import Theorems.hex_ad.hex_b9.Thm_GlobalTheory_CompanionTheory_NuPull_nu_pull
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
theorem solution : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : CrystallineSemistableComparison.Res l K) {N : ℕ} (hT : Mid.TeichmullerCongruence r N) {M M' : Model l K} (u : M.X ⟶ M'.X) (hu : u ≫ M'.p = M.p) (n j : ℕ) (x : B.Hc (B.schFn M'.p) (okToOC l K) true n j), Mid.nu r M n j hT (B.pullHc (okToOC l K) (B.schMap u hu) true n j x) = pullM r u hu n j (Mid.nu r M' n j hT x) := by
  first | exact @GlobalTheory.CompanionTheory.NuPull.nu_pull | exact GlobalTheory.CompanionTheory.NuPull.nu_pull | (intros; apply GlobalTheory.CompanionTheory.NuPull.nu_pull <;> assumption)
