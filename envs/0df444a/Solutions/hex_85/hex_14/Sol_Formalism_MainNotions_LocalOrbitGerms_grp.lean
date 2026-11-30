-- Prove2me | solution 1 for Formalism.MainNotions.LocalOrbitGerms.grp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:51:15.207802+00:00
-- url     : https://prove2.me/submissions/3d02ff1c-2f4b-4484-a583-1abd1d29ec7b

import Definitions.hex_b9.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermExpansionMatrixFunction
import Definitions.hex_14.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EqZeroOfIdealCompact
import Definitions.hex_b4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelQuotientFinite
import Definitions.hex_8b.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AddedBlockKernelSupport
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_f8.hex_ea.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_IsIntOfLatOfLe
import Definitions.hex_4f.hex_0f.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_MulInvBlockDiagApplySameBlock
import Definitions.hex_e6.hex_91.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_ExistsContinuousLowerUpperEntry
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Theorems.hex_b9.hex_45.Thm_Formalism_MainNotions_LocalOrbitGerms_Grp_dep_left
import Theorems.hex_3d.hex_f0.Thm_Formalism_MainNotions_LocalOrbitGerms_Grp_dep_right
import Theorems.hex_fe.hex_1d.Thm_Formalism_MainNotions_LocalOrbitGerms_Grp_isCoord_up
import Theorems.hex_38.hex_6a.Thm_Formalism_MainNotions_LocalOrbitGerms_Grp_isCoord_low
import Theorems.hex_2f.hex_47.Thm_Formalism_MainNotions_LocalOrbitGerms_Grp_meas_map_of
import Theorems.hex_39.hex_4c.Thm_Formalism_MainNotions_LocalOrbitGerms_Grp_meas_int
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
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
open MeasureTheory Matrix Formalism.DoubleCosetMeasures
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalOrbitGerms
namespace Formalism.MainNotions.LocalOrbitGerms
theorem _root_.solution (hS : TriangularShearMeasurePreserving) : UnipotentProductMeasureInvariant := by
  intro K _ _ _ _ _ _ μ _ _ R hR s t sb hsb
  have hcL := Grp.isCoord_low (K := K) s t sb hsb
  have hcU := Grp.isCoord_up (K := K) s.sum
  haveI : SFinite (Grp.meas hcL μ) := by
    first
      | (unfold Grp.meas
         infer_instance)
      | exact inferInstanceAs (SFinite ((Measure.pi fun _ => μ).map (Grp.homeo hcL).toMeasurableEquiv))
  haveI : SFinite (Grp.meas hcU μ) := by
    first
      | (unfold Grp.meas
         infer_instance)
      | exact inferInstanceAs (SFinite ((Measure.pi fun _ => μ).map (Grp.homeo hcU).toMeasurableEquiv))
  refine ⟨Grp.meas hcL μ, Grp.meas hcU μ, ⟨fun g => ?_⟩, ⟨fun g => ?_⟩, inferInstance, inferInstance,
    Grp.meas_int hcL μ R hR, Grp.meas_int hcU μ R hR, fun G => ?_⟩
  · exact Grp.meas_map_of hcL hS μ (· * g) (continuous_mul_right g)
      (fun i x x' h => Grp.dep_right (P := PW sb) (fun p hp => hp.1) _ g.2.1 i x x' h)
  · exact Grp.meas_map_of hcU hS μ (g * ·) (continuous_mul_left g)
      (fun i x x' h => Grp.dep_left (P := PU s.sum) (fun p hp => hp) _ g.2 i x x' h)
  · have h1 : MeasurePreserving (Grp.homeo hcL).toMeasurableEquiv (Measure.pi fun _ => μ) (Grp.meas hcL μ) :=
      ⟨(Grp.homeo hcL).toMeasurableEquiv.measurable, rfl⟩
    have h2 : MeasurePreserving (Grp.homeo hcU).toMeasurableEquiv (Measure.pi fun _ => μ) (Grp.meas hcU μ) :=
      ⟨(Grp.homeo hcU).toMeasurableEquiv.measurable, rfl⟩
    have h3 := h1.prod h2
    rw [← h3.integral_comp' (f := (Grp.homeo hcL).toMeasurableEquiv.prodCongr (Grp.homeo hcU).toMeasurableEquiv)]
    rfl
end Formalism.MainNotions.LocalOrbitGerms
