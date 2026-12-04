-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBQ.mem_of_sub_pre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:41:06.955197+00:00
-- url     : https://prove2.me/submissions/b6cbf130-d6f4-47d3-aa48-6013a83f9ded

import Definitions.hex_a2.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerMatrixBlockThreeMul
import Definitions.hex_bf.hex_3d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDomP
import Definitions.hex_5b.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothnessOnGoodSet
import Definitions.hex_50.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerMatrixLeviBlockThree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBQ
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
namespace Formalism.FourierDecayAlt.P.PBQ
theorem _root_.solution {k n : ℕ} {S : Set (B.Mat k n)} {f : B.Mat k n → B.Mat k n} {V : Set (B.Mat k n)}
    (hVO : V ⊆ {g | f g ∈ S}) {g : B.Mat k n} (hg : g ∈ V) : f g ∈ S := hVO hg
end Formalism.FourierDecayAlt.P.PBQ
