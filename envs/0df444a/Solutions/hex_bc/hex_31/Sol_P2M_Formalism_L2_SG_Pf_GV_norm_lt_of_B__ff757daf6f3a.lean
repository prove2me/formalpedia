-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_GV_norm_lt_of_B__ff757daf6f3a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:32:38.979254+00:00
-- url     : https://prove2.me/submissions/93506ef2-31aa-42aa-acd5-9088194ff1f1

import Mathlib
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Definitions.hex_9a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHModel
import Definitions.hex_9e.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHVolP
import Definitions.hex_9f.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_VolUDensity
import Definitions.hex_8a.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_UnGrpHaarProbExists
import Definitions.hex_a6.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_BridgeA
import Definitions.hex_30.hex_36.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGVol
import Theorems.hex_d9.hex_05.Thm_Formalism_L2_SG_Pf_GV_norm_skMat_sq
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.GV
open Formalism.MainNotions.S ReciprocityTheory.ChartRestriction.DS Formalism.L2.SG.Pf.BH.Model
variable {k : ℕ}
namespace Formalism.L2.SG.Pf.GV
theorem _root_.solution {ρ : ℝ} (hρ : 0 < ρ) {x : UCo k} (hx : x ∈ Bρ k ρ) : ‖x‖ < ρ := by
  have hx' : ‖RLk (skMat x)‖ < ρ := hx
  refine lt_of_le_of_lt ?_ hx'
  have hsq := norm_skMat_sq x
  have hnn : 0 ≤ ‖RLk (skMat x)‖ := norm_nonneg _
  have h2 : 0 ≤ ∑ p : Low k, ‖x.2 p‖ ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  have h3 : 0 ≤ ∑ a, (x.1 a) ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg hnn).2 fun a => ?_,
    (pi_norm_le_iff_of_nonneg hnn).2 fun p => ?_⟩
  · have h1 : (x.1 a) ^ 2 ≤ ∑ b, (x.1 b) ^ 2 :=
      Finset.single_le_sum (f := fun b => (x.1 b) ^ 2) (fun b _ => sq_nonneg (x.1 b)) (Finset.mem_univ a)
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (x.1 a), abs_nonneg (x.1 a)]
  · have h1 : ‖x.2 p‖ ^ 2 ≤ ∑ q : Low k, ‖x.2 q‖ ^ 2 :=
      Finset.single_le_sum (f := fun q => ‖x.2 q‖ ^ 2) (fun q _ => sq_nonneg _) (Finset.mem_univ p)
    nlinarith [norm_nonneg (x.2 p)]
end Formalism.L2.SG.Pf.GV
