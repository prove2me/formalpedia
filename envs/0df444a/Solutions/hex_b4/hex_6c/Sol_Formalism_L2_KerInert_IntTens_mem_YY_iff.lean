-- Prove2me | solution 1 for Formalism.L2.KerInert.IntTens.mem_YY_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:16:21.331942+00:00
-- url     : https://prove2.me/submissions/09553d99-c41d-4d8a-b605-e2e79faa4d8d

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_be.hex_0c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsIntTens
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_c7.hex_63.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KerJet
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_9b.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntTens
import Theorems.hex_fd.hex_9f.Thm_Formalism_L2_KerInert_IntTens_entB_YY
import Theorems.hex_13.hex_54.Thm_Formalism_L2_KerInert_IntTens_sglB_YY
import Theorems.hex_f8.hex_3e.Thm_Formalism_L2_KerInert_IntTens_sum_sglB_entB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.IntTens
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
variable {D : D7} {N N' n n' m m' : ℕ} (eR : Fin N' ≃ Fin n' × Fin m') (eC : Fin N ≃ Fin n × Fin m)
namespace Formalism.L2.KerInert.IntTens
theorem _root_.solution (y : Matrix (Fin N') (Fin N) D.host.E) :
    y ∈ YYl D (Formalism.MainNotions.StandardLatticesGL3.stdL D N) (Formalism.MainNotions.StandardLatticesGL3.stdL D N') ↔
      ∀ I J, entB (D := D) eR eC I J y ∈ YYl D (Formalism.MainNotions.StandardLatticesGL3.stdL D m) (Formalism.MainNotions.StandardLatticesGL3.stdL D m') := by
  constructor
  · intro hy I J; exact entB_YY eR eC I J y hy
  · intro h
    rw [← sum_sglB_entB eR eC y]
    exact Submodule.sum_mem _ fun I _ => Submodule.sum_mem _ fun J _ => sglB_YY eR eC I J _ (h I J)
end Formalism.L2.KerInert.IntTens
