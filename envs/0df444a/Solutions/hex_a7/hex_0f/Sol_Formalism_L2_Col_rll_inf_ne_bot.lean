-- Prove2me | solution 1 for Formalism.L2.Col.rll_inf_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:05:31.668968+00:00
-- url     : https://prove2.me/submissions/0d6e003a-f2fc-42f6-aa8a-8a6920feb5bf

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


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
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (n : ℕ) [NeZero n] (ST : Finset (Pl E))
namespace Formalism.L2.Col
theorem _root_.solution : (ST.inf fun P : Pl E => P.asIdeal) ≠ ⊥ := by
  intro h
  have h1 : (∏ P ∈ ST, P.asIdeal) ≤ ⊥ := h ▸ Ideal.prod_le_inf
  have h2 : (∏ P ∈ ST, P.asIdeal) ≠ 0 := Finset.prod_ne_zero_iff.2 fun P _ => P.ne_bot
  exact h2 (le_bot_iff.1 h1)
end Formalism.L2.Col
