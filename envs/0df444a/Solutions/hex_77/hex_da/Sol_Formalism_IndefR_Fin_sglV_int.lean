-- Prove2me | solution 1 for Formalism.IndefR.Fin.sglV_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:45:50.215844+00:00
-- url     : https://prove2.me/submissions/760563eb-ba51-4fee-b5b2-b9152d13d0f8

import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_f2.hex_e0.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.IndefR.Fin
theorem _root_.solution {a : v.adicCompletion F} (ha : a ∈ v.adicCompletionIntegers F) : sglV v a ∈ intAf F := by
  first
    | (intro w
       by_cases h : w = v
       · subst h
         rw [sglV_same]
         exact ha
       · rw [sglV_ne _ _ h]
         exact zero_mem _)
    | (intro w
       by_cases h : w = v
       · subst h
         show evalV F w (sglV w a) ∈ _
         rw [sglV_same]
         exact ha
       · show evalV F w (sglV v a) ∈ _
         rw [sglV_ne _ _ h]
         exact zero_mem _)
end Formalism.IndefR.Fin
