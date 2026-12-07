-- Prove2me | solution 1 for GlobalTheory.SchwartzHadamard.hasFDerivAt_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:27:05.397235+00:00
-- url     : https://prove2.me/submissions/47964305-0cc1-4ca5-9074-286c4e9f2b75

import Mathlib
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_42.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormIteratedFDerivRemCompLe
import Definitions.hex_f7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantFunctionalRestrict
import Theorems.hex_b4.hex_1f.Thm_GlobalTheory_SchwartzHadamard_contDiff_dSnd
import Theorems.hex_6c.hex_ea.Thm_GlobalTheory_SchwartzHadamard_hasFDerivAt_slice
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_70.hex_62.Thm_GlobalTheory_Mass_IsFinProj_continuous
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_72.hex_25.Thm_GlobalTheory_RealWeil_IsHeis_continuous
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_5e.hex_07.Thm_GlobalTheory_UAut_IsConstTermOn_continuous
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.ArchSch
open MeasureTheory Filter Topology
open scoped SchwartzMap ContDiff
open GlobalTheory GlobalTheory.SchwartzHadamard
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
namespace GlobalTheory.SchwartzHadamard
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ × Y → E}
    (hF : ContDiff ℝ ∞ F) (x : Y) :
    HasFDerivAt (fun x => ∫ s in (0 : ℝ)..1, F (s, x)) (∫ s in (0 : ℝ)..1, dSnd F (s, x)) x := by
  haveI : ProperSpace Y := FiniteDimensional.proper_real Y
  have hc : Continuous (dSnd F) := (contDiff_dSnd hF).continuous
  obtain ⟨C, hC⟩ := ((isCompact_uIcc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_closedBall x 1)).exists_bound_of_continuousOn hc.continuousOn
  have c1 : ∀ y, Continuous fun s : ℝ => F (s, y) := fun y => hF.continuous.comp (by fun_prop)
  exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x s => F (s, x))
    (F' := fun x s => dSnd F (s, x)) (s := Metric.closedBall x 1) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds x one_pos)
    (Eventually.of_forall fun y => (c1 y).aestronglyMeasurable) ((c1 x).intervalIntegrable _ _)
    (hc.comp (by fun_prop : Continuous fun s : ℝ => (s, x))).aestronglyMeasurable
    (Eventually.of_forall fun s hs y hy => hC (s, y) ⟨Set.uIoc_subset_uIcc hs, hy⟩) intervalIntegrable_const
    (Eventually.of_forall fun s _ y _ => hasFDerivAt_slice hF s y)
end GlobalTheory.SchwartzHadamard
