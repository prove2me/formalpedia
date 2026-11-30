-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU.cS_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:58:17.647683+00:00
-- url     : https://prove2.me/submissions/4ec24868-aa2a-4ec7-a1fe-71fa6294097c

import Mathlib
import Definitions.hex_da.hex_9a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_Statement
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
import Theorems.hex_e0.hex_50.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_conj_conj
import Theorems.hex_f1.hex_02.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_mem_cS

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
theorem _root_.solution (𝔞 𝔟 : IdE D) : cS D (𝔞 * 𝔟) = cS D 𝔞 * cS D 𝔟 := by
  apply le_antisymm
  · intro x hx
    have key : ∀ w ∈ 𝔞 * 𝔟, D.host.conj w ∈ cS D 𝔞 * cS D 𝔟 := by
      intro w hw
      refine Submodule.mul_induction_on hw ?_ ?_
      · intro a ha b hb
        rw [map_mul]
        exact Submodule.mul_mem_mul (by rw [mem_cS, conj_conj]; exact ha)
          (by rw [mem_cS, conj_conj]; exact hb)
      · intro u v hu hv; rw [map_add]; exact add_mem hu hv
    have := key _ hx
    rwa [conj_conj] at this
  · intro x hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      show D.host.conj (a * b) ∈ 𝔞 * 𝔟
      rw [map_mul]; exact Submodule.mul_mem_mul ha hb
    · intro u v hu hv; exact add_mem hu hv
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU
