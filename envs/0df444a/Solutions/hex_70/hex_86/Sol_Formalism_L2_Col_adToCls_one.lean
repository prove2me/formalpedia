-- Prove2me | solution 1 for Formalism.L2.Col.adToCls_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:53:46.299581+00:00
-- url     : https://prove2.me/submissions/49cf5d97-0a01-4258-a6a1-3c49d700f835

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Theorems.hex_62.hex_d3.Thm_Formalism_L2_Col_adToCls_mk
import Theorems.hex_87.hex_a1.Thm_Formalism_L2_Col_decoOf_one
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base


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
theorem _root_.solution : adToCls hc n ST SG H (Quotient.mk'' (1 : UAd hc n)) = decoCls n ST SG H (DecoSet.base E n ST SG) := by
  rw [adToCls_mk]
  exact congrArg _ (decoOf_one ST SG)
end Formalism.L2.Col
