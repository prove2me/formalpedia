-- Prove2me | solution 1 for Formalism.L2.Col.hiConj_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:05:53.341267+00:00
-- url     : https://prove2.me/submissions/aad3cc17-dd1b-44cd-853c-4c794ed07f0b

import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {I J : Ideal (𝓞 E)} (hI : HiConj I) (hJ : HiConj J) : HiConj (I * J) := by
  intro a ha
  refine Submodule.mul_induction_on (C := fun r => cO E r ∈ I * J) ha (fun x hx y hy => ?_) (fun x y hx hy => ?_)
  · rw [map_mul]
    exact Ideal.mul_mem_mul (hI x hx) (hJ y hy)
  · rw [map_add]
    exact Ideal.add_mem _ hx hy
end Formalism.L2.Col
