-- Prove2me | solution 1 for Formalism.L2.Host.CharEx.resInf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:09:04.196904+00:00
-- url     : https://prove2.me/submissions/8c34f904-5005-4931-bb6d-c0cd2bcba8a7

import Definitions.hex_85.hex_89.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExGen
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a8.hex_f3.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExHost

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.L2.Host.CharEx
variable {L : Type} [Field L] [NumberField L] (F : Type) [Field F] [NumberField F] [Algebra F L]
namespace Formalism.L2.Host.CharEx
theorem _root_.solution (χ : HChar L) (w : InfinitePlace F) (k : Fˣ) : χ.resInf w k = χ.1 (aFi F w k) := by
  unfold HChar.resInf aFi
  rw [map_prod, MonoidHom.finset_prod_apply]
  exact Finset.prod_congr rfl fun w' _ => rfl
end Formalism.L2.Host.CharEx
