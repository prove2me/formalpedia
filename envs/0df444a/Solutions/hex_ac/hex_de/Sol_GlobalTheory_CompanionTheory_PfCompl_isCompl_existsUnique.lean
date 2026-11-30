-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PfCompl.isCompl_existsUnique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:32:35.814138+00:00
-- url     : https://prove2.me/submissions/56bdd3fc-df3d-434e-933d-d5095c85222c

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_e9.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueCompEq
import Definitions.hex_00.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsComplExistsUnique
import Theorems.hex_81.hex_79.Thm_GlobalTheory_CompanionTheory_PfCompl_existsUnique_comp_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PfCompl
namespace GlobalTheory.CompanionTheory.PfCompl
theorem _root_.solution :
    ∀ (B : Type) [CommRing B] (T : Type) [CommRing T] (π : B) (g : B →+* T), IsCompl π g →
      ∀ (T₁ : Type) [CommRing T₁] (x : B →+* T₁), IsAdicComplete (Ideal.span {x π}) T₁ →
        ∃! ψ : T →+* T₁, ψ.comp g = x := by
  intro B _ T _ π g h T₁ _ x hc
  exact existsUnique_comp_eq π g h.surj h.inj x hc
end GlobalTheory.CompanionTheory.PfCompl
