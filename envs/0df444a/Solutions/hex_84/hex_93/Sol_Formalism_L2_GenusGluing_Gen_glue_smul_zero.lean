-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.glue_smul_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:09:46.933734+00:00
-- url     : https://prove2.me/submissions/85d6c135-ef9f-40a2-832f-71876db83851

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
theorem _root_.solution {f e : A} (hfe : f * e = 0) (M Y : Matrix m m A) :
    f • (glueM e M * Y) = f • Y := by
  rw [glueM, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, smul_add, smul_smul, smul_smul,
    hfe, zero_smul, zero_add, mul_sub, mul_one, hfe, sub_zero]
end Formalism.L2.GenusGluing.Gen
