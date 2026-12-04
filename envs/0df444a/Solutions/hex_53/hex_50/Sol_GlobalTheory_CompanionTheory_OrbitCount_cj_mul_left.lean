-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OrbitCount.cj_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:19:39.661345+00:00
-- url     : https://prove2.me/submissions/305ff31e-c3e1-419b-84d4-2b222a9ece03

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_f7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiagonalDoubleCosets
import Theorems.hex_9e.hex_d4.Thm_GlobalTheory_CompanionTheory_OrbitCount_mem_cj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT PositivityTheory.Rg.BcB.G8.Fin
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbitCount
variable {H : Type} [Group H]
namespace GlobalTheory.CompanionTheory.OrbitCount
theorem _root_.solution (L : Subgroup H) (t x : H) : cj L (t * x) = cj (cj L x) t := by
  ext g
  rw [mem_cj, mem_cj, mem_cj]
  have e : (t * x)⁻¹ * g * (t * x) = x⁻¹ * (t⁻¹ * g * t) * x := by group
  rw [e]
end GlobalTheory.CompanionTheory.OrbitCount
