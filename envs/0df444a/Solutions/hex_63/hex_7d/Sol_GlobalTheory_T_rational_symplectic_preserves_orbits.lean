-- Prove2me | solution 1 for GlobalTheory.T.rational_symplectic_preserves_orbits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:20:37.606118+00:00
-- url     : https://prove2.me/submissions/3575762b-b603-4373-8eb8-1753481ab446

import Mathlib
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSymplecticPreservesOrbits
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_c2.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSymplecticPreservesOrbitsStatement
import Theorems.hex_ae.hex_e3.Thm_GlobalTheory_SymplecticOrbit_sameOrbit_actU_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ g : ℕ, ∀ γ : Sp g, (∀ i k, ∃ r : ℚ, γ.mat i k = r) → ∀ M : Submodule ℤ (Fl g), IsRatLat M → IsRatLat (latAct M γ) ∧ ∀ P ∈ cov (siegel g) g, ∀ Q ∈ cov (siegel g) g, SameOrbit tauU M P Q ↔ SameOrbit tauU (latAct M γ) (actU γ P) (actU γ Q) := by
  first | exact @GlobalTheory.SymplecticOrbit.sameOrbit_actU_iff | exact GlobalTheory.SymplecticOrbit.sameOrbit_actU_iff | (intros; apply GlobalTheory.SymplecticOrbit.sameOrbit_actU_iff <;> assumption)
end _root_.GlobalTheory.T
