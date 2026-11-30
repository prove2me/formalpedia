-- Prove2me | solution 1 for Formalism.L2.LocGap.Gal.FrobQ_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:53:30.574547+00:00
-- url     : https://prove2.me/submissions/6a243427-7be7-4e9c-b1d9-605f3a57bd1a

import Mathlib
import Definitions.hex_8c.hex_91.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormLeOneIffIsIntegral
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_4e.hex_d9.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalQ0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.DiscreteGroups
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.L2.LocGap.Gal
theorem _root_.solution (x : Om l) : FrobQ l x = LocalClassField.frobK l (Q0 l) x := rfl
end Formalism.L2.LocGap.Gal
