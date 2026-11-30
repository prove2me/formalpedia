-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL.fd_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:00:27.345+00:00
-- url     : https://prove2.me/submissions/65887aea-5cd7-4203-8c0f-32b22f9df068

import Mathlib
import Definitions.hex_da.hex_9a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_Statement
import Definitions.hex_28.hex_28.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_OrderOfSignGroupDvdTwo
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits MeasureTheory
variable (D : D7)
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL
theorem _root_.solution {V : Type*} [AddGroup V] [MeasurableSpace V] (μ : Measure V) :
    IsAddFundamentalDomain (⊥ : AddSubgroup V) Set.univ μ where
  nullMeasurableSet := nullMeasurableSet_univ
  ae_covers := Filter.Eventually.of_forall fun _ => ⟨0, Set.mem_univ _⟩
  aedisjoint := fun a b hab => absurd (Subtype.ext ((AddSubgroup.mem_bot.mp a.2).trans
    (AddSubgroup.mem_bot.mp b.2).symm)) hab
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL
