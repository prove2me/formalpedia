-- Prove2me | solution 1 for Formalism.L2.S.Pv.Chart.hJ_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:11:25.808614+00:00
-- url     : https://prove2.me/submissions/42c3822e-3c2e-4140-943e-9868326d16db

import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_39.hex_f4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_ChartLaw
import Theorems.hex_8b.hex_1e.Thm_Formalism_L2_S_Pv_Chart_hJ_add
import Theorems.hex_7d.hex_51.Thm_Formalism_L2_S_Pv_Chart_hJ_zero
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open Finset Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.Chart
variable {n r : ℕ} (ε : Fin n → Bool)
namespace Formalism.L2.S.Pv.Chart
theorem _root_.solution {ι : Type*} (s : Finset ι) (x : Fin n → ℂ) (g : ι → Fin n → ℂ) :
    hJ ε x (∑ i ∈ s, g i) = ∑ i ∈ s, hJ ε x (g i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, hJ_zero]
  · intro i t hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hJ_add, ih]
end Formalism.L2.S.Pv.Chart
