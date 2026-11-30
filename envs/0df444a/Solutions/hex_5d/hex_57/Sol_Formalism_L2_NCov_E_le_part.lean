-- Prove2me | solution 1 for Formalism.L2.NCov.E_le_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:31:13.779648+00:00
-- url     : https://prove2.me/submissions/6f192c0c-f672-4cb9-9080-b64da4418cc7

import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_f4.hex_0d.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverLen
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Theorems.hex_70.hex_29.Thm_Formalism_L2_NCov_E_le_W_pt
import Theorems.hex_99.hex_a4.Thm_Formalism_L2_NCov_W_le_part

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Module Module.End
open Formalism Formalism.L2 Formalism.L2.NCov
variable {O K V : Type} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
variable [IsLocalRing O]
namespace Formalism.L2.NCov
theorem _root_.solution (T : Subalgebra O (End K V)) (ψ : T →ₐ[O] O) : E T ψ ≤ part T (cls ψ) :=
  (E_le_W_pt T ψ).trans (W_le_part T ψ)
end Formalism.L2.NCov
