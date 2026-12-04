-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.LocalProvisionModel.beO_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:14:59.83664+00:00
-- url     : https://prove2.me/submissions/fcf6c914-c10c-4aef-ab18-51eaed881d66

import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_42.hex_6e.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyCoefficientFieldPrime
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Theorems.hex_52.hex_3c.Thm_Formalism_MainNotions_DIV_Inh_LocalProvisionModel_beO_self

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
open Formalism.BasicNotions Formalism.MainNotions.ModuliIntegralCharts NumberField
open Formalism.MainNotions.DIV.Inh.LocalProvisionModel
variable (D : D7)
namespace Formalism.MainNotions.DIV.Inh.LocalProvisionModel
theorem _root_.solution (a : 𝓞 D.host.E) (h : a ≠ 0) : 0 < beO D a a := by
  rw [beO_self]
  let σ0 : D.host.E →ₐ[ℚ] ℂ := D.host.φ₀.toRatAlgHom
  have ha : (a : D.host.E) ≠ 0 := by exact_mod_cast h
  have hs : σ0 (a : D.host.E) ≠ 0 := (map_ne_zero σ0).mpr ha
  exact lt_of_lt_of_le (Complex.normSq_pos.mpr hs)
    (Finset.single_le_sum (f := fun σ : D.host.E →ₐ[ℚ] ℂ => Complex.normSq (σ (a : D.host.E)))
      (fun σ _ => Complex.normSq_nonneg _) (Finset.mem_univ σ0))
end Formalism.MainNotions.DIV.Inh.LocalProvisionModel
