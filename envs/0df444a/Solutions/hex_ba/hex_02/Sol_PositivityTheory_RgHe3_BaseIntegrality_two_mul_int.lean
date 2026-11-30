-- Prove2me | solution 1 for PositivityTheory.RgHe3.BaseIntegrality.two_mul_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:50:55.052324+00:00
-- url     : https://prove2.me/submissions/6f85b6bc-d161-4b7c-aa2c-b80843231665

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_f3.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_IntegerLowerBounds_BaseOfFarModelsFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.UnitaryDecomposition PositivityTheory.RgHe
open PositivityTheory.RgHe3.BaseIntegrality
namespace PositivityTheory.RgHe3.BaseIntegrality
theorem _root_.solution {m : ℕ} {lam : Fin m → ℝ} (h : Formalism.QuantumDeterminants.IsHCParam lam) (a : Fin m) :
    ∃ z : ℤ, 2 * lam a = z := by
  obtain ⟨k, hk⟩ := h.2 a
  exact ⟨2 * k + (m : ℤ) - 1, by push_cast; linarith⟩
end PositivityTheory.RgHe3.BaseIntegrality
