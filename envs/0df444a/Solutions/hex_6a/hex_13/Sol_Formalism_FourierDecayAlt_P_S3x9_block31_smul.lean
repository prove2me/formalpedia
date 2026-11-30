-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.S3x9.block31_smul
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T21:20:46.049966+00:00
-- url     : https://prove2.me/submissions/b088d515-06f2-4cc8-97ac-a199fd411582

import Definitions.hex_df.hex_73.Def_Formalism_HermitianCurvature_MemParahoricTimesPrincipalCongruenceIff
import Definitions.hex_ab.hex_17.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Minors
import Definitions.hex_7d.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block32EqZeroOfUnipotent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3x9
open Matrix Finset
open Formalism.FourierDecayAlt.S3
open Formalism.DoubleCosetMeasures (IsUpUni IsLowUni upUniG)
namespace Formalism.FourierDecayAlt.P.S3x9
theorem _root_.solution {A : Type} [CommRing A] {r k : ℕ} (c : A) (x : Matrix (Idx r k) (Idx r k) A) :
    b31 (c • x) = c • b31 x := rfl
end Formalism.FourierDecayAlt.P.S3x9
