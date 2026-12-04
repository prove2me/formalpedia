-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage2.passage_concrete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:34:07.026365+00:00
-- url     : https://prove2.me/submissions/454c08e0-ca55-4f51-adc7-2193e7c255c3

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
import Theorems.hex_c8.hex_f8.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_passage_from_representation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage2
open Formalism.L2.Indef Formalism.L2.GlobalTheoryTheory.DivPassage
namespace Formalism.L2.GlobalTheoryTheory.DivPassage2
theorem _root_.solution : PassageConcrete := by
  intro K _ _ _ _ E _ _ Pg r ρs k _ Pl0 T J _ F ψ Zs N S0 S1 B hF hL hE0 hE1 hS0 hS1 hla hMu hD0 hD1
    hGL hGI hEC hEO hES hEI hEA hDM hXI hNS
  exact passage_from_representation K F.base _ _ N S0 S1 (Formalism.L2.DIV.G0 Pg r) _ _ _ _ B hF hL hE0 hE1 hS0 hS1 hla hMu
    hD0 hD1 hGL hGI hEC hEO hES hEI hEA hDM hXI hNS
end Formalism.L2.GlobalTheoryTheory.DivPassage2
