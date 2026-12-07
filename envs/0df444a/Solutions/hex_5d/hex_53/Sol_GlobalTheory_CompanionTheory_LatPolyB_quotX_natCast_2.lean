-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.LatPolyB.quotX_natCast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:06:48.384024+00:00
-- url     : https://prove2.me/submissions/a1390935-8ba7-4d99-8df7-2da25c287cf6

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_e1.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedPolyLatticeHyp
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
open DividedPowers CrystallineSemistableComparison.Pb Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatPolyB
variable (l : ℕ) [Fact l.Prime]
theorem solution (n : ℕ) : quotX l (n : ℤ_[l][X] ⧸ Ideal.span {(X : ℤ_[l][X])}) = n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
