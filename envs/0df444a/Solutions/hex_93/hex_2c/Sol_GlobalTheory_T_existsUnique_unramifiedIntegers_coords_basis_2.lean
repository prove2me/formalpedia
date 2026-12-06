-- Prove2me | solution 2 for GlobalTheory.T.existsUnique_unramifiedIntegers_coords_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:44:16.94165+00:00
-- url     : https://prove2.me/submissions/4066c22a-5919-49dc-81a8-b3c235aa6fb5

import Mathlib
import Definitions.hex_de.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueUnramifiedIntegersCoordsBasis
import Definitions.hex_88.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbWInjective
import Definitions.hex_f7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueUnramifiedIntegersCoordsBasisStatement
import Theorems.hex_81.hex_9f.Thm_GlobalTheory_PrismSplit_existsUnique_coords


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Prism GlobalTheory.PrismS
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (emb : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → (↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1)), Function.Injective emb → ∀ (d : ℕ) (o : Module.Basis (Fin d) ℤ_[l] ↥(OL LL)) (y : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ↥(OL LL)), ∃! c : Fin d → WK K, ∀ k, y k = ∑ i, o i * embW (emb k) (c i) := by
  first | exact @GlobalTheory.PrismSplit.existsUnique_coords | exact GlobalTheory.PrismSplit.existsUnique_coords | (intros; apply GlobalTheory.PrismSplit.existsUnique_coords <;> assumption)
end _root_.GlobalTheory.T
