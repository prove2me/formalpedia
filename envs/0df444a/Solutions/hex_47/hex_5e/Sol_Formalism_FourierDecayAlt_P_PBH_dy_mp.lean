-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.dy_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:43:58.190481+00:00
-- url     : https://prove2.me/submissions/1b0cf3cd-a2e6-4a38-83ee-e585f7eb06f6

import Definitions.hex_fd.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LinearFormRadicalRankOne
import Definitions.hex_54.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OuterProductMatrix
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Dx2.Split Dx2.SplitM
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution : MeasurePreserving (fun q : (G.UT 1 → ℂ) × (Fin 1 → ℝ) => q.2 0) volume volume := by
  haveI : IsEmpty (G.UT 1) := ⟨fun p => absurd p.2 (by rw [Subsingleton.elim p.1.2 p.1.1]; exact lt_irrefl _)⟩
  haveI : IsProbabilityMeasure (volume : Measure (G.UT 1 → ℂ)) := by
    rw [show (volume : Measure (G.UT 1 → ℂ)) = Measure.pi (fun _ => volume) from rfl, Measure.pi_of_empty]
    infer_instance
  exact (volume_preserving_funUnique (Fin 1) ℝ).comp measurePreserving_snd
end Formalism.FourierDecayAlt.P.PBH
