-- Prove2me | solution 1 for GlobalTheory.T.exists_invariant_simplicial_labelled_fan_refinement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:25:12.363479+00:00
-- url     : https://prove2.me/submissions/fd0a18a9-b230-4d1a-bc0a-d8fa68842502

import Mathlib
import Definitions.hex_37.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantSimplicialLabelledFanRefinement
import Mathlib
import Definitions.hex_36.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SimpLabMinValOne
import Definitions.hex_04.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantSimplicialLabelledFanRefinementStatement
import Theorems.hex_b6.hex_65.Thm_GlobalTheory_PolFan_exists_simpLab_refinement
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (q : ℕ) (ψ : InvFun (𝓞 E)), (∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X], Dominates H.bar X) → IsPolyFan H.bar q ψ → IsTwInv H ψ → ∃ φ lab : InvFun (𝓞 E), IsPolyFan H.bar q φ ∧ IsTwInv H φ ∧ IsTwInv H lab ∧ SimpLab H.bar q φ lab ∧ Subordinate H.bar q φ ψ := by
  first | exact @GlobalTheory.PolFan.exists_simpLab_refinement | exact GlobalTheory.PolFan.exists_simpLab_refinement | (intros; apply GlobalTheory.PolFan.exists_simpLab_refinement <;> assumption)
end _root_.GlobalTheory.T
