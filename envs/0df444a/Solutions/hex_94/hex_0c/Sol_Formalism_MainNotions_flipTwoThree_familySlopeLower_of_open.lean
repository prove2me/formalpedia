-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.familySlopeLower_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:38:24.156215+00:00
-- url     : https://prove2.me/submissions/897d1b07-0393-47c2-9245-9810788c22bb

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_3d.hex_97.Thm_Formalism_MainNotions_flipTwoThree_ramifiedLattice_of_chain_estimates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField
open Formalism.HermitianLattices.TraceIntegrality (Numbers wt plus MeanSquareWeightBound)
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (h : FamilySlopeLowerOpenPart Fm) : ConclusionF5 Fm := by
  intro Cn
  obtain ⟨C, hC⟩ := ramifiedLattice_of_chain_estimates Cn
  obtain ⟨x0, h0⟩ := h
  exact ⟨C, max x0 (max Cn 1), fun x hx hx1 i =>
    hC _ x (le_trans (le_max_right _ _) hx) (h0 x (le_trans (le_max_left _ _) hx) hx1 i)⟩
end Formalism.MainNotions.flipTwoThree
