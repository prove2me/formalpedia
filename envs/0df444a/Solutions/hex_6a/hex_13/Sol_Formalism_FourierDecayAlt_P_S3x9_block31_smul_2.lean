-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.S3x9.block31_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:46:03.854296+00:00
-- url     : https://prove2.me/submissions/77271bfd-7dfe-4e61-ae6a-22180f3d160a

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
theorem solution {A : Type} [CommRing A] {r k : ℕ} (c : A) (x : Matrix (Idx r k) (Idx r k) A) :
    b31 (c • x) = c • b31 x := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
