-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GenCOUP.lift_comm_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:54:39.160838+00:00
-- url     : https://prove2.me/submissions/457313ab-fb9f-4333-bb20-4e13a37a4c8b

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
import Definitions.hex_60.hex_7b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialCommutesWeightOperator
import Definitions.hex_5d.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EvaluationLiftDegreeZero
import Theorems.hex_22.hex_af.Thm_CompanionTheory_D_DSIC_lift_ann
import Theorems.hex_35.hex_65.Thm_CompanionTheory_D_LK_lift_ann
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_be.hex_78.Thm_GlobalTheory_CompanionTheory_KoszulBd_lift_ann


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GenCOUP
open CompanionTheory.RgExh.U CompanionTheory.D.LK CompanionTheory.D.LK.Car
open Formalism.REAL (GlRel)
open CompanionTheory.D.DSIC (KRel)
variable {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.GenCOUP
theorem _root_.solution (T : Module.End ℂ V) (i : Pos n) :
    Commute (lift n T : Module.End ℂ (Cn n V)) (ann i) := LinearMap.ext fun y => lift_ann T i y
end GlobalTheory.CompanionTheory.GenCOUP
