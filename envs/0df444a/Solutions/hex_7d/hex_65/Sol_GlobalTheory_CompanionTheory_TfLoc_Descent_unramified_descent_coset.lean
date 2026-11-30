-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TfLoc.Descent.unramified_descent_coset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:43:06.242837+00:00
-- url     : https://prove2.me/submissions/a9924f39-c8f6-413f-b5cc-8bb9bc27770c

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_53.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedExtensionIntegralBasis
import Definitions.hex_44.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeThirdProperty
import Theorems.hex_60.hex_b4.Thm_GlobalTheory_CompanionTheory_TfLoc_Descent_descent_core
import Theorems.hex_80.hex_37.Thm_GlobalTheory_CompanionTheory_UnramDict_unramifiedDictionary_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TfLoc GlobalTheory.CompanionTheory.TfLoc.Descent
namespace GlobalTheory.CompanionTheory.TfLoc.Descent
theorem _root_.solution : TraceOneIntegralElement → L1 → L3 := by
  intro hc _ k E _ _ _ _ _ _ _ _ _ _ _ _ hU σ hσ n g hg
  obtain ⟨hv, hk, -⟩ := GlobalTheory.CompanionTheory.UnramDict.unramifiedDictionary_a k E hU σ hσ
  obtain ⟨-, x, y, hxy, hd⟩ := hc k E hU σ hσ
  have hint : ∀ z ∈ intO E, σ z ∈ intO E := by
    intro z hz
    rw [Valuation.mem_integer_iff] at hz ⊢
    rw [hv σ z]
    exact hz
  have hℓ : σ ^ Module.finrank k E = 1 := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  exact descent_core σ hσ hint (fun a ha => (hk a).2 ha) Module.finrank_pos hℓ x y hxy hd g hg
end GlobalTheory.CompanionTheory.TfLoc.Descent
