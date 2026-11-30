-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnramDual.unramified_trace_one_dual_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:53:37.828228+00:00
-- url     : https://prove2.me/submissions/5fea0e4b-1de2-4eca-afba-0cac40dfaa3b

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_3f.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDualFamilyHolds
import Theorems.hex_94.hex_54.Thm_GlobalTheory_CompanionTheory_UnramDual_dual_of_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnramDual
namespace GlobalTheory.CompanionTheory.UnramDual
theorem _root_.solution : PositivityTheory.Rg.Tf.Loc.IntegralBasisUnramified → PositivityTheory.Rg.Tf.Loc.TraceOneIntegralElement := by
  intro hb k E _ _ _ _ _ _ _ _ _ _ _ _ hU σ hσ
  obtain ⟨⟨b, hbi, hbr⟩, -, hres⟩ := hb k E hU σ hσ
  exact dual_of_basis σ b hbi hbr hres
end GlobalTheory.CompanionTheory.UnramDual
