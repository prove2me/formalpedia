-- Prove2me | solution 1 for Formalism.MainNotions.GappedMultiplicityBounds.thrDS_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:45:38.943106+00:00
-- url     : https://prove2.me/submissions/9e6e4c0f-6204-4202-b72a-81a571c371e3

import Definitions.hex_64.hex_73.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HCFdegRGap
import Definitions.hex_f9.hex_b8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesExistence_LowKMultOneG
import Definitions.hex_1d.hex_9f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeFamilyOfGappedMultiplicity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.MainNotions Formalism.MainNotions.GappedMultiplicityBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.StandardLattice PI.UnitaryGroupMassFormula.HCFdegRGap
namespace Formalism.MainNotions.GappedMultiplicityBounds
theorem _root_.solution {N : ℕ} (ε : Fin N → Bool) {h : ℝ}
    (hh : 32 * (N : ℝ) * ((Finset.univ.filter (fun a => ε a = true)).card : ℝ) *
      ((Finset.univ.filter (fun a => ε a = false)).card : ℝ) + 2 < h) :
    Formalism.MainNotions.GapDS.thrDS ε < h := by
  have h0 : (0 : ℝ) ≤ (N : ℝ) * ((Finset.univ.filter (fun a => ε a = true)).card : ℝ) *
      ((Finset.univ.filter (fun a => ε a = false)).card : ℝ) := by positivity
  show (N : ℝ) * ((Finset.univ.filter (fun a => ε a = true)).card : ℝ) *
      ((Finset.univ.filter (fun a => ε a = false)).card : ℝ) + 1 < h
  linarith
end Formalism.MainNotions.GappedMultiplicityBounds
