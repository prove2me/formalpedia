-- Prove2me | solution 1 for Formalism.L2.Fam.DivCQ.mem_QpOf_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:25:08.468133+00:00
-- url     : https://prove2.me/submissions/b336ce99-77ef-44d3-bfac-8d62c306a16c

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_UnitaryNorms_UnrAEPf
import Definitions.hex_29.hex_8e.Def_Formalism_LocalToGlobal_NumberFieldFamilies_RamifiedPrimesTrivialTuple
import Theorems.hex_51.hex_28.Thm_Formalism_L2_Fam_DivCQ_mem_QpOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.DivCQ
open Formalism.BasicNotions Formalism.L2.Host
variable {D : D7} {C : CharFrame D} {nch : NChoice D}
namespace Formalism.L2.Fam.DivCQ
theorem _root_.solution (Tp : TupTied D C nch) (hf : XiRamFin Tp) (μ p) :
    p ∈ QpOf Tp hf μ ↔ p.Prime ∧ ∃ w, OverP D.host p w ∧ ¬ (Tp.xi μ).UnrAt w := mem_QpOf Tp hf μ p
end Formalism.L2.Fam.DivCQ
