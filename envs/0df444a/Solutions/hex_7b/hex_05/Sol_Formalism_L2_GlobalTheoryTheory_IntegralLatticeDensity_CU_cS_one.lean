-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU.cS_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:31:03.511012+00:00
-- url     : https://prove2.me/submissions/76524a27-a452-47d7-8f4d-a473d75faff6

import Mathlib
import Definitions.hex_da.hex_9a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_Statement
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
import Theorems.hex_e0.hex_50.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_conj_conj
import Theorems.hex_f1.hex_02.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_mem_cS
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits
variable (D : D7)
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU
theorem _root_.solution : cS D 1 = 1 := by
  ext x
  rw [mem_cS, Submodule.mem_one, Submodule.mem_one]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨conjO D y, ?_⟩
    change D.host.conj (y : D.host.E) = x
    rw [show (y : D.host.E) = algebraMap (𝓞 D.host.E) D.host.E y from rfl, hy, conj_conj]
  · rintro ⟨y, hy⟩
    refine ⟨conjO D y, ?_⟩
    change D.host.conj (y : D.host.E) = D.host.conj x
    rw [show (y : D.host.E) = algebraMap (𝓞 D.host.E) D.host.E y from rfl, hy]
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU
