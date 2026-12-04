-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.slice_orbital_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:12:55.578643+00:00
-- url     : https://prove2.me/submissions/0c17f725-d741-46f6-8ccc-20921faf3d08

import Definitions.hex_8d.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceOmBlock
import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
import Definitions.hex_7a.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceOrbitalBlock
import Theorems.hex_a2.hex_78.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_GlobalTheory_sliceOmBlock

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.P.FormNormSumIdentities.SliceOmBlock := Formalism.FourierDecayAlt.P.FormNormSumIdentities.GlobalTheory.sliceOmBlock
end Formalism.FourierDecayAlt.P
