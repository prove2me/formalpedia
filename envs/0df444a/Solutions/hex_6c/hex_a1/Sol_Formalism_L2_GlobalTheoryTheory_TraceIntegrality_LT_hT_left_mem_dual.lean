-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.hT_left_mem_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:10:29.715658+00:00
-- url     : https://prove2.me/submissions/dd913360-7c68-4e0b-8470-33f800579734

import Mathlib
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_d4.hex_17.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTArith
import Theorems.hex_af.hex_58.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_mem_dual_one_iff
import Theorems.hex_7e.hex_e0.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_hT_smul_left
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField FractionalIdeal
open scoped nonZeroDivisors
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
theorem _root_.solution (S : HSpace E) (L : Submodule (𝓞 E) S.V) (z : S.V) (hz : TrDual S L z)
    {l : S.V} (hl : l ∈ L) : S.hT l z ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) := by
  rw [mem_dual_one_iff]
  intro w
  have hm : (starO w) • l ∈ L := L.smul_mem _ hl
  have := hz _ hm
  rw [← algebraMap_smul E (starO w) l, hT_smul_left] at this
  have e : star (algebraMap (𝓞 E) E (starO w)) * S.hT l z = S.hT l z * (w : E) := by
    rw [show algebraMap (𝓞 E) E (starO w) = star (w : E) from rfl, star_star, mul_comm]
  rwa [e] at this
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
