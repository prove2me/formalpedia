-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Unram.unramifiedDictionary_part_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:46:33.726804+00:00
-- url     : https://prove2.me/submissions/e11ef377-b1a0-444d-bf25-d09bb0005b0d

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_e3.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDictionaryPartB
import Theorems.hex_0a.hex_b0.Thm_GlobalTheory_CompanionTheory_Unram_integral_basis
import Theorems.hex_16.hex_aa.Thm_GlobalTheory_CompanionTheory_Unram_uniformiser_of_unramified
import Theorems.hex_bf.hex_63.Thm_GlobalTheory_CompanionTheory_Unram_exists_moved

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Unram
namespace GlobalTheory.CompanionTheory.Unram
theorem _root_.solution : D0a → IntegralBasisUnramified := by
  intro hA k E _ _ _ _ _ _ _ _ _ _ _ _ hU σ hσ
  obtain ⟨hval, hint, -⟩ := hA k E hU σ hσ
  refine ⟨integral_basis k E hint, uniformiser_of_unramified hU, ?_⟩
  intro j hj0 hjn
  have hord : orderOf σ = Module.finrank k E := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
  have hne : σ ^ j ≠ 1 := pow_ne_one_of_lt_orderOf hj0.ne' (hord ▸ hjn)
  obtain ⟨x, hx, hx1⟩ := exists_moved hU (σ ^ j) hne (hval (σ ^ j))
  exact ⟨x, hx, hx1⟩
end GlobalTheory.CompanionTheory.Unram
