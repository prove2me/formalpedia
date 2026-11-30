-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LongWeylElement.blk_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T16:36:47.76156+00:00
-- url     : https://prove2.me/submissions/4ed23902-19ca-4a79-93da-f90208da6f7d

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_e4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianLeviVectorBaseOrthogonal
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Theorems.hex_af.hex_eb.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_lev_mm
import Theorems.hex_79.hex_b3.Thm_Formalism_FourierDecayAlt_P_B2x2_lev_mm
import Theorems.hex_1f.hex_09.Thm_Formalism_FourierDecayAlt_P_B2x6_lev_mm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal NNReal
open Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.B Formalism.QuantumDeterminants Formalism.REAL
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LongWeylElement
namespace Formalism.FourierDecayAlt.P.LongWeylElement
theorem _root_.solution (k r' : ℕ) (x : Mt k r') : blk k r' (levM k r' x) = x := by
  funext s t
  exact lev_mm k r' (Matrix.of x) s t
end Formalism.FourierDecayAlt.P.LongWeylElement
