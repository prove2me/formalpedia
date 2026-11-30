-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.intB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:21:14.533822+00:00
-- url     : https://prove2.me/submissions/b86736b9-a174-43f1-a0b0-60ae09b1d17e

import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
import Definitions.hex_8c.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosB
import Theorems.hex_34.hex_be.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_AB_pos
import Theorems.hex_f5.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_rpow_shift
import Theorems.hex_2f.hex_37.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_mulS_mem
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_40.hex_8c.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_ae_SS
import Theorems.hex_20.hex_30.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_aesm_of_contOn
import Theorems.hex_5d.hex_18.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_contOn_PiO
import Theorems.hex_b7.hex_eb.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_cont_sP
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_isClosed_SS
import Theorems.hex_09.hex_c4.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_norm_PiO
import Theorems.hex_c0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_sP_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  (D : RealPlaceData k r Wp Wp)
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
theorem _root_.solution (H : Hyp D) {c : Mat k r → ℂ} {C a : ℝ} (hc : Coef c C a) (ξ : Wp) {x : Mat k r}
    (hx : x ∈ GV k r) : Integrable (fun p => star (c (x * sP p)) • PiO D p ξ) (D.μW.prod D.μN) := by
  have ha : 0 ≤ a := by linarith [hc.a0, AB_pos (k := k) (r := r)]
  have haB : AB k r ≤ a := by linarith [hc.a0, AB_pos (k := k) (r := r)]
  refine ((H.sint a haB).const_mul (C * (cc k r * gN x) ^ a * ‖ξ‖)).mono' ?_ ?_
  · refine aesm_of_contOn (isClosed_SS H.cw H.cn D.z) ?_ (ae_SS D)
    exact (continuous_star.comp_continuousOn (hc.cont.comp (continuous_const.matrix_mul cont_sP).continuousOn
      fun p hp => mulS_mem D H hx hp)).smul (contOn_PiO D ξ)
  · filter_upwards [ae_SS D] with p hp
    rw [norm_smul, norm_star, norm_PiO D hp]
    have b1 := hc.bd _ (mulS_mem D H hx hp)
    have b2 := rpow_shift H.gl hx (sP_mem H.cg hp) ha
    calc ‖c (x * sP p)‖ * ‖ξ‖ ≤ C * gN (x * sP p) ^ (-a) * ‖ξ‖ := mul_le_mul_of_nonneg_right b1 (norm_nonneg _)
      _ ≤ C * ((cc k r * gN x) ^ a * gN (sP p) ^ (-a)) * ‖ξ‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b2 hc.C0) (norm_nonneg _)
      _ = C * (cc k r * gN x) ^ a * ‖ξ‖ * gN (sP p) ^ (-a) := by ring
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
