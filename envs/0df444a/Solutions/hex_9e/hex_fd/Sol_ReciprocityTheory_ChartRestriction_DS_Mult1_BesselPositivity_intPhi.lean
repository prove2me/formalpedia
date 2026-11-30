-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.intPhi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:33:47.524312+00:00
-- url     : https://prove2.me/submissions/49f50531-27ef-4a33-b52a-7a339f607064

import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
import Definitions.hex_8c.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosB
import Theorems.hex_b2.hex_b5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_intG
import Theorems.hex_65.hex_f0.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_isClosed_GS
import Theorems.hex_24.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_ae_GS
import Theorems.hex_0f.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_contOn_Kf
import Theorems.hex_2a.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_contOn_cGS
import Theorems.hex_11.hex_77.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_pt_bd
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_40.hex_8c.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_ae_SS
import Theorems.hex_20.hex_30.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_aesm_of_contOn
import Theorems.hex_02.hex_94.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_bp_ae_mem
import Theorems.hex_63.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_bp_sf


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
theorem _root_.solution (H : Hyp D) {c : Mat k r → ℂ} {C a : ℝ} (hc : Coef c C a) (ξ : Wp) :
    Integrable (fun g : Mt k r => phi D c ξ (Matrix.of g)) D.μG := by
  have := bp_sf D.haarG
  have := bp_sf D.haarW
  have := bp_sf D.haarN
  have ha2 : AB k r ≤ a / 2 := by linarith [hc.a0]
  set K : ℝ := C ^ 2 * ‖ξ‖ ^ 2 * (cc k r)⁻¹ ^ (-(a / 2)) with hK
  set I : ℝ := ∫ p, gN (sP p) ^ (-(a / 2)) ∂(D.μW.prod D.μN) with hI
  have hAm : AEStronglyMeasurable (fun g : Mt k r => Aq D c ξ (Matrix.of g)) D.μG :=
    (aesm_of_contOn (isClosed_GS D H) ((contOn_cGS D H hc).mul
      ((contOn_Kf D ξ).comp continuous_snd.continuousOn fun w hw => hw.2)) (ae_GS D)).integral_prod_right'
  have hof : Continuous (fun g : Mt k r => (Matrix.of g : Mat k r)) := continuous_id
  have hGc : IsClosed {g : Mt k r | (Matrix.of g : Mat k r) ∈ GV k r} := (H.cg k r).closed.preimage hof
  have hcm : AEStronglyMeasurable (fun g : Mt k r => star (c (Matrix.of g))) D.μG :=
    aesm_of_contOn (α := Mt k r) hGc
      (continuous_star.comp_continuousOn (hc.cont.comp hof.continuousOn fun g hg => hg))
      (bp_ae_mem D.haarG)
  refine ((intG D H.gi ha2).const_mul (K * I)).mono' (hcm.mul hAm) ?_
  filter_upwards [bp_ae_mem D.haarG] with g hg
  have hSi := H.sint _ ha2
  unfold phi Aq
  rw [norm_mul, norm_star]
  calc ‖c (Matrix.of g)‖ * ‖∫ p, c (Matrix.of g * sP p) * Kf D ξ p ∂(D.μW.prod D.μN)‖
      ≤ ‖c (Matrix.of g)‖ * ∫ p, ‖c (Matrix.of g * sP p) * Kf D ξ p‖ ∂(D.μW.prod D.μN) :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
    _ = ∫ p, ‖c (Matrix.of g)‖ * ‖c (Matrix.of g * sP p) * Kf D ξ p‖ ∂(D.μW.prod D.μN) :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ p, (K * gN (Matrix.of g : Mat k r) ^ (-(a / 2))) * gN (sP p) ^ (-(a / 2)) ∂(D.μW.prod D.μN) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun p => by positivity)
          (hSi.const_mul _) ?_
        filter_upwards [ae_SS D] with p hp
        have := pt_bd D H hc ξ hg hp
        rw [norm_mul]
        calc ‖c (Matrix.of g)‖ * (‖c (Matrix.of g * sP p)‖ * ‖Kf D ξ p‖)
            = ‖c (Matrix.of g * sP p)‖ * ‖c (Matrix.of g)‖ * ‖Kf D ξ p‖ := by ring
          _ ≤ _ := this
          _ = _ := by rw [hK]; ring
    _ = K * I * gN (Matrix.of g : Mat k r) ^ (-(a / 2)) := by rw [integral_const_mul, hI]; ring
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
