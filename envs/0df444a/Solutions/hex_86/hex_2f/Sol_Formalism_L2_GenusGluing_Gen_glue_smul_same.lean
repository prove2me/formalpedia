-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.glue_smul_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:08:41.891952+00:00
-- url     : https://prove2.me/submissions/4152a1e3-f4ad-48b7-bd91-ad226e07f997

import Definitions.hex_78.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GlueExists
import Definitions.hex_b6.hex_3f.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_GlueSmulSame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
variable {A : Type} [CommRing A] {m : Type} [Fintype m] [DecidableEq m]
namespace Formalism.L2.GenusGluing.Gen
theorem _root_.solution {f e : A} (hfe : f * e = f) (M Y : Matrix m m A) :
    f • (glueM e M * Y) = f • (M * Y) := by
  rw [glueM, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, smul_add, smul_smul, smul_smul,
    hfe, mul_sub, mul_one, hfe, sub_self, zero_smul, add_zero]
end Formalism.L2.GenusGluing.Gen
