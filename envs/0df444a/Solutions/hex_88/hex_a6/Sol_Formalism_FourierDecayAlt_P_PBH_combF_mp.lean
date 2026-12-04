-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.combF_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:15:09.873127+00:00
-- url     : https://prove2.me/submissions/289715ad-0849-4ac9-aaa1-1c1f6a71b304

import Definitions.hex_fd.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LinearFormRadicalRankOne
import Definitions.hex_54.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OuterProductMatrix
import Theorems.hex_ef.hex_99.Thm_Formalism_FourierDecayAlt_P_PBH_consR_mp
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
theorem _root_.solution : MeasurePreserving (combF (k := k) (j := j) (ρ := ρ)) volume volume := by
  exact (volume_preserving_pi fun _ => consR_mp).comp
    (MeasurePreserving.symm _ (measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _ => volume) (fun _ => volume)))
end Formalism.FourierDecayAlt.P.PBH
