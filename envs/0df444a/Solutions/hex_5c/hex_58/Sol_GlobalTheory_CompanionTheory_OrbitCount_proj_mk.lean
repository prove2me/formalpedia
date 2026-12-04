-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OrbitCount.proj_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:19:56.884309+00:00
-- url     : https://prove2.me/submissions/9363cb3d-6154-44ea-9290-e90ee7797344

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_f7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiagonalDoubleCosets
import Theorems.hex_35.hex_3b.Thm_GlobalTheory_CompanionTheory_OrbitCount_mk_eq_iff
import Theorems.hex_aa.hex_1a.Thm_GlobalTheory_InfAdeleCM_mk_eq_iff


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
variable {Z L : Subgroup H} {Δ M : Subgroup (H × H)}
namespace GlobalTheory.CompanionTheory.OrbitCount
theorem _root_.solution (hΔ : ∀ g, g ∈ Δ ↔ g.1 = g.2 ∧ g.1 ∈ Z) (hM : ∀ g, g ∈ M ↔ g.1 ∈ L ∧ g.2 ∈ L)
    (y : H × H) : proj Z L Δ M (DoubleCoset.mk Δ M y) = DoubleCoset.mk Z L y.1 := by
  obtain ⟨t, ht, l, hl, l', hl', e1, -⟩ :=
    (mk_eq_iff hΔ hM (Quotient.out (DoubleCoset.mk Δ M y)) y).1
      (DoubleCoset.out_eq' Δ M (DoubleCoset.mk Δ M y))
  rw [proj, DoubleCoset.eq]
  exact ⟨t, ht, l, hl, e1⟩
end GlobalTheory.CompanionTheory.OrbitCount
