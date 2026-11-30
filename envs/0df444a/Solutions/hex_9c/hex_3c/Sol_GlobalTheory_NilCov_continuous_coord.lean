-- Prove2me | solution 1 for GlobalTheory.NilCov.continuous_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:03:56.942123+00:00
-- url     : https://prove2.me/submissions/49404a20-df30-4b2b-8304-5bea0de3ff0d

import Mathlib
import Definitions.hex_90.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IpLEqZeroOfMemSpan
import Definitions.hex_cb.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeMeasureMatrixAlgebraSubgroupLocalAsymptoticStatement
import Definitions.hex_b0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingTriangularShearStatement
import Definitions.hex_c5.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoVolumeSublevelDivPowStatement
import Definitions.hex_bb.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeProductOverGradingLayersStatement
import Definitions.hex_bb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalLieCoordinatesStatement
import Definitions.hex_b4.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceCoordSqSumLeHilbertSchmidtUnitaryGroupStatement
import Definitions.hex_27.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeLeProdLayersUnipotent
import Theorems.hex_f6.hex_6e.Thm_GlobalTheory_NilCov_continuous_uMat_sub_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas Formalism.REAL
noncomputable section
open GlobalTheory GlobalTheory.NilCov
variable {n : ℕ} {ε : Fin n → Bool} {d : ℕ}
namespace GlobalTheory.NilCov
theorem _root_.solution (E : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    Continuous fun (g : UJ ε) (i : Fin d) => ipL (E i) (uMat g - 1) :=
  continuous_pi fun i => (ipL (E i)).continuous_of_finiteDimensional.comp continuous_uMat_sub_one
end GlobalTheory.NilCov
