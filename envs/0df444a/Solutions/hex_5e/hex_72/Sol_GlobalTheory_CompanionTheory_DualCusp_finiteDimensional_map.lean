-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DualCusp.finiteDimensional_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:32:40.711959+00:00
-- url     : https://prove2.me/submissions/149b7986-ae4e-427a-9032-574f795d18eb

import Mathlib
import Definitions.hex_b9.hex_1b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_IsCuspFormDualMap
import Definitions.hex_3a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothConjugateInverseMem
import Definitions.hex_2e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartStarInvT
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_9c.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFormConjugateInverse
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec
open PositivityTheory.PRW.GKD GlobalTheory.SmGL GlobalTheory.ThetaPull
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualCusp
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CompanionTheory.DualCusp
theorem _root_.solution (S : Submodule ℂ (Sm E a)) (hS : FiniteDimensional ℂ S) :
    FiniteDimensional ℂ (S.map (dual E a)) := by
  obtain ⟨s, rfl⟩ := (Submodule.fg_iff_finiteDimensional S).2 hS
  rw [Submodule.map_span]
  exact (Submodule.fg_iff_finiteDimensional _).1 (Submodule.fg_span (s.finite_toSet.image _))
end GlobalTheory.CompanionTheory.DualCusp
