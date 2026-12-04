-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OrbitCount.cj_eq_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:19:37.737271+00:00
-- url     : https://prove2.me/submissions/ca64003c-55e5-48a6-90ac-be3419d9a434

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
theorem _root_.solution {K : Subgroup H} {t : H} (h1 : ∀ c ∈ K, t * c * t⁻¹ ∈ K)
    (h2 : ∀ c ∈ K, t⁻¹ * c * t ∈ K) : cj K t = K := by
  ext g
  rw [mem_cj]
  constructor
  · intro h
    have := h1 _ h
    have e : t * (t⁻¹ * g * t) * t⁻¹ = g := by group
    rwa [e] at this
  · exact h2 g
end GlobalTheory.CompanionTheory.OrbitCount
