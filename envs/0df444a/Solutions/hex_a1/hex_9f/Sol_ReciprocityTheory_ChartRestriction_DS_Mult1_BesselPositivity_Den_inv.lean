-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.Den_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:22:11.843403+00:00
-- url     : https://prove2.me/submissions/d6c835b2-5191-4081-9fb0-8057c77654d7

import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
import Definitions.hex_8c.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosB
import Theorems.hex_c5.hex_bf.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_meas_rhoS
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_25.hex_24.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_mp_Lq
import Theorems.hex_21.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_sP_Lq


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
theorem _root_.solution (H : Hyp D) (x : Mat k r) {q₀ : Mt k r × Mt k r} (hq : q₀ ∈ SS D.z) :
    Den D (x * sP q₀) = Den D x := by
  have hmp := mp_Lq D H.ci hq
  have e := integral_map (μ := D.μW.prod D.μN) hmp.measurable.aemeasurable
    (f := fun q => rho (x * sP q)) (meas_rhoS x).aestronglyMeasurable
  rw [hmp.map_eq] at e
  unfold Den
  rw [e]
  congr 1; funext q; rw [sP_Lq hq, mul_assoc]
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
