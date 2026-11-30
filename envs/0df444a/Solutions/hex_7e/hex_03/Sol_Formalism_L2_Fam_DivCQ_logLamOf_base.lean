-- Prove2me | solution 1 for Formalism.L2.Fam.DivCQ.logLamOf_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:25:02.987012+00:00
-- url     : https://prove2.me/submissions/9eff54c8-52c0-478c-975c-323b05611de3

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_UnitaryNorms_UnrAEPf
import Definitions.hex_29.hex_8e.Def_Formalism_LocalToGlobal_NumberFieldFamilies_RamifiedPrimesTrivialTuple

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
attribute [instance] ConjAt.instM ConjAt.instMi ConjAt.instMf ConjAt.instT ConjAt.instTi ConjAt.instTf
namespace Formalism.L2.Fam.DivCQ
theorem _root_.solution (A : (D.what₂.LL →+* ℂ) → ConjAt D) (j π) :
    logLamOf A j π D.what₂.embLL = Real.log (D.what₂.lamP D.what₂.mu0 j π) := if_pos rfl
end Formalism.L2.Fam.DivCQ
