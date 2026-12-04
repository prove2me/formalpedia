-- Prove2me | solution 1 for Formalism.L2.Col.rlc_I_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:22:39.762157+00:00
-- url     : https://prove2.me/submissions/3f077861-8073-44af-bf16-021dfbf928d4

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))
namespace Formalism.L2.Col
theorem _root_.solution : rlc_I ST ≠ ⊥ := by
  intro h
  have h1 : ∏ P ∈ ST, P.asIdeal ≤ rlc_I ST := Ideal.prod_le_inf
  rw [h, le_bot_iff] at h1
  exact (Finset.prod_ne_zero_iff.2 fun P _ => P.ne_bot) h1
end Formalism.L2.Col
