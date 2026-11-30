-- Prove2me | solution 1 for GlobalTheory.T.parahoric_levi_unipotent_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:23:32.254315+00:00
-- url     : https://prove2.me/submissions/293ca977-f825-448c-b61b-54c66b2f2600

import Mathlib
import Definitions.hex_b6.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParahoricLeviUnipotentLower
import Definitions.hex_c9.hex_8a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MetaplecticLowRank_LowC
import Definitions.hex_26.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParahoricLeviUnipotentLowerStatement
import Theorems.hex_d7.hex_89.Thm_GlobalTheory_CompanionTheory_MoyPrasad_factor_Gx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.LowerBoundConstant GlobalTheory GlobalTheory.Published GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n s : ℕ) (d : Fin s → ℕ) (e : (Σ a, Fin (d a)) ≃ Fin n), ∀ g ∈ Gx k e,
    ∃ m ∈ (Gx k e).comap (leviEmb k e), ∃ x ∈ unipRad k e, ∃ c ∈ lowC k e, g = leviEmb k e m * x * c := by
  first | exact @GlobalTheory.CompanionTheory.MoyPrasad.factor_Gx | exact GlobalTheory.CompanionTheory.MoyPrasad.factor_Gx | (intros; apply GlobalTheory.CompanionTheory.MoyPrasad.factor_Gx <;> assumption)
end _root_.GlobalTheory.T
