-- Prove2me | solution 1 for Formalism.L2.Col.HeckeExHost.conjO_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:56:29.197914+00:00
-- url     : https://prove2.me/submissions/b5c3e5ab-cad8-476a-8273-578d1ff26879

import Mathlib
import Definitions.hex_be.hex_c8.Def_Formalism_LocalToGlobal_Columns_HeckeEx
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_a3.hex_81.Def_Formalism_LocalToGlobal_Columns_HeckeExHost
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.HeckeExHost
open Formalism.L2.Host Formalism.L2.Host.CharEx Formalism.L2.Col.HeckeEx Formalism.L2.DIV
open scoped Pointwise
variable {X : Fields}
namespace Formalism.L2.Col.HeckeExHost
theorem _root_.solution (hX : X.Ok) (a : 𝓞 X.F) : X.conjO (algebraMap (𝓞 X.F) (𝓞 X.E) a) = algebraMap (𝓞 X.F) (𝓞 X.E) a := by
  apply RingOfIntegers.ext
  show starRingEnd X.E (algebraMap (𝓞 X.E) X.E (algebraMap (𝓞 X.F) (𝓞 X.E) a)) =
    algebraMap (𝓞 X.E) X.E (algebraMap (𝓞 X.F) (𝓞 X.E) a)
  rw [starRingEnd_apply, ← IsScalarTower.algebraMap_apply (𝓞 X.F) (𝓞 X.E) X.E,
    IsScalarTower.algebraMap_apply (𝓞 X.F) X.F X.E]
  exact hX.star_F _
end Formalism.L2.Col.HeckeExHost
