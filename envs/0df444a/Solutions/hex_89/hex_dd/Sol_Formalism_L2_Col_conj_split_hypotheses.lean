-- Prove2me | solution 1 for Formalism.L2.Col.conj_split_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:20:28.242922+00:00
-- url     : https://prove2.me/submissions/7c0465f3-04b3-467a-9f41-111ddee3fd3d

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_fe.hex_91.Def_Formalism_LocalToGlobal_Columns_NeighbourConjOfTopNeighbour
import Theorems.hex_7d.hex_d3.Thm_Formalism_L2_Col_conjugatePrime_conjugatePrime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
variable (P : HeightOneSpectrum (𝓞 E)) (hne : conjPrime₂ P ≠ P) (hST : ∀ R : ST, R.1 ≠ P ∧ R.1 ≠ conjPrime₂ P)
  (hSG : ∀ w : SG, w.1 ≠ P ∧ w.1 ≠ conjPrime₂ P)
include hne hST hSG
namespace Formalism.L2.Col
theorem _root_.solution : conjPrime₂ (conjPrime₂ P) ≠ conjPrime₂ P ∧ (∀ R : ST, R.1 ≠ conjPrime₂ P ∧ R.1 ≠ conjPrime₂ (conjPrime₂ P)) ∧
    (∀ w : SG, w.1 ≠ conjPrime₂ P ∧ w.1 ≠ conjPrime₂ (conjPrime₂ P)) := by
  refine ⟨?_, fun R => ?_, fun w => ?_⟩ <;> rw [conjugatePrime_conjugatePrime]
  · exact Ne.symm hne
  · exact ⟨(hST R).2, (hST R).1⟩
  · exact ⟨(hSG w).2, (hSG w).1⟩
end Formalism.L2.Col
