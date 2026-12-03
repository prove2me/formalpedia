-- Prove2me | solution 1 for Formalism.L2.Col.adToCls_adClsOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:10:22.09074+00:00
-- url     : https://prove2.me/submissions/d6dbe4e6-5d12-4d98-b9bc-d16697cefb42

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Theorems.hex_62.hex_d3.Thm_Formalism_L2_Col_adToCls_mk
import Theorems.hex_d8.hex_bf.Thm_Formalism_L2_Col_decoOf_ptOf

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
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
namespace Formalism.L2.Col
theorem _root_.solution (hS : DecoPtSurj hc n ST SG) (d : DecoSet E n ST SG) :
    adToCls hc n ST SG H (adClsOf hc n ST SG H d) = decoCls n ST SG H d := by
  unfold adClsOf
  rw [adToCls_mk, decoOf_ptOf hc n ST SG hS]
end Formalism.L2.Col
