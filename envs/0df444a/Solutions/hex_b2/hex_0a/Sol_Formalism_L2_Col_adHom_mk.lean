-- Prove2me | solution 1 for Formalism.L2.Col.adHom_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:54.656574+00:00
-- url     : https://prove2.me/submissions/8417ac0f-c625-47ed-9e87-613fa9eb1fa3

import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_f9.hex_1c.Def_Formalism_LocalToGlobal_Columns_Adelic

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
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ)
variable [NeZero n] (ST SG : Finset (Pl E))
variable (H : Subgroup (GLG E n SG))
namespace Formalism.L2.Col
theorem _root_.solution (γ : URat hc n) (k : JH hc n ST SG H) :
    adHom hc n ST SG H ((γ, (k : JH hc n ST SG H ⧸ (redH hc n ST SG H).ker)) : AdG hc n ST SG H) =
      (ratHom hc n γ, redH hc n ST SG H k) := rfl
end Formalism.L2.Col
