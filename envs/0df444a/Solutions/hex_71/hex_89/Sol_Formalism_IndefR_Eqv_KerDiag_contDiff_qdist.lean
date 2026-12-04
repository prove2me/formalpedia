-- Prove2me | solution 1 for Formalism.IndefR.Eqv.KerDiag.contDiff_qdist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:05:14.777689+00:00
-- url     : https://prove2.me/submissions/14d81815-783a-42d1-af01-9f6beaafdfa5

import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Definitions.hex_c6.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ApproxId
import Theorems.hex_8a.hex_40.Thm_Formalism_IndefR_Eqv_KerDiag_contDiff_entry
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Metric Topology
open scoped ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.KerDiag
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace Formalism.IndefR.Eqv.KerDiag
theorem _root_.solution : ContDiff ℝ ∞ (qdist (n := n)) := by
  unfold qdist
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  have he : ContDiff ℝ ∞ (fun m : Matrix (Fin n) (Fin n) ℂ => m i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j) :=
    (contDiff_entry i j).sub contDiff_const
  exact ((Complex.reCLM.contDiff.comp he).pow 2).add ((Complex.imCLM.contDiff.comp he).pow 2)
end Formalism.IndefR.Eqv.KerDiag
