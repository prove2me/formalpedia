-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Mult1.Cut3H.hsVec_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:34:03.283175+00:00
-- url     : https://prove2.me/submissions/7a6512dc-de13-4756-9de8-d83b84e76812

import Definitions.hex_c4.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StCut1p
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_1a.hex_fe.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HsInnerSmulSmul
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open ReciprocityTheory.ChartRestriction.DS.Mult1.Cut3H
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
theorem solution (c : ℂ) (A : Wp →L[ℂ] Wp) : hsVec (c • A) = c • hsVec A := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
