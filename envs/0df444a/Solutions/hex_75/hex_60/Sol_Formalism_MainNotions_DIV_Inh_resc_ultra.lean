-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.resc_ultra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:50:58.336903+00:00
-- url     : https://prove2.me/submissions/5226d012-e91f-4124-aa5d-1b8ad0d62986

import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_42.hex_6e.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyCoefficientFieldPrime
import Theorems.hex_38.hex_9b.Thm_Formalism_MainNotions_DIV_Inh_resc_norm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.MainNotions.ModuliIntegralCharts
variable (K : Type) [NormedField K] [IsUltrametricDist K] (s : ℝ) (hs : 0 < s)
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution : IsUltrametricDist (WithAbs (rescAbs K s hs)) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (fun x y => by
    have h := IsUltrametricDist.norm_add_le_max x.ofAbs y.ofAbs
    rw [resc_norm, resc_norm, resc_norm]
    have h2 : ‖(x + y).ofAbs‖ ^ s ≤ (max ‖x.ofAbs‖ ‖y.ofAbs‖) ^ s :=
      Real.rpow_le_rpow (norm_nonneg _) h hs.le
    refine h2.trans ?_
    rcases le_total ‖x.ofAbs‖ ‖y.ofAbs‖ with h | h
    · rw [max_eq_right h]; exact le_max_right _ _
    · rw [max_eq_left h]; exact le_max_left _ _)
end Formalism.MainNotions.DIV.Inh
