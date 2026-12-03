-- Prove2me | solution 1 for Formalism.L2.Col.stabRat_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:07:22.180184+00:00
-- url     : https://prove2.me/submissions/6e0593b7-07aa-4bc7-9ffa-4a0a5cf7fd43

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Theorems.hex_db.hex_28.Thm_Formalism_L2_Col_rlc_ratHom_stabRat
import Theorems.hex_7d.hex_9c.Thm_Formalism_L2_Col_DecoSet_stab_fst_injective
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd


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
theorem _root_.solution (d : DecoSet E n ST SG) : Function.Injective (stabRat hc n ST SG H d) := by
  intro a b hab
  have h1 : a.1.1 = b.1.1 := by
    rw [← rlc_ratHom_stabRat hc n ST SG H d a, ← rlc_ratHom_stabRat hc n ST SG H d b, hab]
  have ha : ((a.1.1, (a.1.2 : GLG E n SG)) : UF E n × GLG E n SG) • d = d := a.2
  have hb : ((b.1.1, (b.1.2 : GLG E n SG)) : UF E n × GLG E n SG) • d = d := b.2
  have h2 := DecoSet.stab_fst_injective d ha hb h1
  exact Subtype.ext (Prod.ext h1 (Subtype.ext (congrArg Prod.snd h2)))
end Formalism.L2.Col
