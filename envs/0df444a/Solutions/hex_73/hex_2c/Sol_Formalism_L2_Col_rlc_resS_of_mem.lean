-- Prove2me | solution 1 for Formalism.L2.Col.rlc_resS_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:22:44.435303+00:00
-- url     : https://prove2.me/submissions/fe09332c-6645-4fdb-b330-fb76923504f8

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
theorem _root_.solution {P : Pl E} {t : Formalism.L2.Herm.intAf F E} (h : t ∈ Formalism.L2.DIV.idS F P.asIdeal) :
    Formalism.L2.DIV.resS F P t = 0 := by
  unfold Formalism.L2.DIV.resS
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 h, map_zero]
end Formalism.L2.Col
