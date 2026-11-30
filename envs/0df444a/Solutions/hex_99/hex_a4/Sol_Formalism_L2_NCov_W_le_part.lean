-- Prove2me | solution 1 for Formalism.L2.NCov.W_le_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:23:30.14411+00:00
-- url     : https://prove2.me/submissions/a25de0cc-273f-4285-9168-fd185b025c6c

import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_f4.hex_0d.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverLen
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta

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
theorem _root_.solution (T : Subalgebra O (End K V)) (ψ : T →ₐ[O] O) : W T (pt ψ) ≤ part T (cls ψ) :=
  le_iSup₂_of_le (f := fun (ψ' : T →ₐ[O] O) (_ : cls ψ' = cls ψ) => W T (pt ψ')) ψ rfl le_rfl
end Formalism.L2.NCov
