-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BesselHermitian.int_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:04:08.127002+00:00
-- url     : https://prove2.me/submissions/a3025233-7a34-4f0a-834e-851b73ba91cb

import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_ab.hex_16.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeHerm
import Theorems.hex_b6.hex_d9.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselHermitian_ae_SSh
import Theorems.hex_fc.hex_7c.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselHermitian_mp_Ivh
import Theorems.hex_dd.hex_2b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselHermitian_key
import Theorems.hex_d5.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselHermitian_int_adj
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.BesselHermitian
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
  (D : RealPlaceData k r Wp Wp) (X : SigData k r)
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.BesselHermitian
theorem _root_.solution (hCI : ConjInv D) (hInv : HaarInv) (hCG : ClosedG) (hCW : ClosedW) (hCN : ClosedN)
    (hUN : UWNormal) (hEA : EllAdd) (u u' : X.Hs) (hI : Integrable (beInt D X u u') (D.μW.prod D.μN)) :
    Integrable (beInt D X u' u) (D.μW.prod D.μN) := by
  have hmp := mp_Ivh D hCI hInv hCW hCN
  have h1 : Integrable (beInt D X u u' ∘ Ivh) (D.μW.prod D.μN) := by
    apply Integrable.comp_measurable _ hmp.measurable
    rw [hmp.map_eq]; exact hI
  refine (int_adj h1).congr ?_
  filter_upwards [ae_SSh D] with p hp
  show ContinuousLinearMap.adjoint (beInt D X u u' (Ivh p)) = beInt D X u' u p
  rw [key D X hCG hCW hCN hUN hEA u' u hp, ContinuousLinearMap.adjoint_adjoint]
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselHermitian
