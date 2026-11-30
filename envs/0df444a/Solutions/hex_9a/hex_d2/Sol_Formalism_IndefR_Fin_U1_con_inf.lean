-- Prove2me | solution 1 for Formalism.IndefR.Fin.U1.con_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:55:26.354526+00:00
-- url     : https://prove2.me/submissions/1fd475d2-a7f0-42dd-ba9f-fa08f1416215

import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_NormNatCastLtOne
import Definitions.hex_1b.hex_10.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SecondCharacterFact
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.InjectiveDecompositionAction NumberField IsDedekindDomain
  Topology Filter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {F : Type} [Field F] [NumberField F]
namespace Formalism.IndefR.Fin.U1
theorem _root_.solution (Δ : F) (a b : AF F) (h : a * a - algebraMap F (AF F) Δ * (b * b) = 1) (w : InfinitePlace F) :
    a.1 w * a.1 w - algebraMap F w.Completion Δ * (b.1 w * b.1 w) = 1 :=
  congrArg (fun z : AF F => z.1 w) h
end Formalism.IndefR.Fin.U1
