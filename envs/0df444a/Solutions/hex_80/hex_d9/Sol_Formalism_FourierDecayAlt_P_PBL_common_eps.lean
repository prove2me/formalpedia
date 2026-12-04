-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBL.common_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:43:20.911696+00:00
-- url     : https://prove2.me/submissions/b285fd43-a24f-4993-b39a-a80d341c089a

import Definitions.hex_11.hex_60.Def_Formalism_HermitianCurvature_StatementKB
import Definitions.hex_73.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfCauchySchwarz
import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
import Definitions.hex_1f.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfChoices

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Finset
open scoped ComplexConjugate ComplexOrder
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBL
theorem _root_.solution {ι : Type} [Fintype ι] (Q : ι → ℝ → Prop) (hmono : ∀ i ε ε', Q i ε → 0 < ε' → ε' ≤ ε → Q i ε')
    (h : ∀ i, ∃ ε, 0 < ε ∧ Q i ε) : ∃ ε, 0 < ε ∧ ∀ i, Q i ε := by
  classical
  choose f hf using h
  by_cases hne : Nonempty ι
  · obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    exact ⟨f i0, (hf i0).1, fun i => hmono i _ _ (hf i).2 (hf i0).1 (hi0 i (Finset.mem_univ i))⟩
  · exact ⟨1, one_pos, fun i => absurd ⟨i⟩ hne⟩
end Formalism.FourierDecayAlt.P.PBL
