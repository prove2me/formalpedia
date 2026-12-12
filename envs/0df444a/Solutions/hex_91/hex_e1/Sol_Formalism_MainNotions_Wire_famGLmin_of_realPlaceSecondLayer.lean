-- Prove2me | solution 1 for Formalism.MainNotions.Wire.famGLmin_of_realPlaceSecondLayer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:42:01.858114+00:00
-- url     : https://prove2.me/submissions/73df3aa7-9b87-4b0c-b687-122eda1cea82

import Definitions.hex_ed.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_RamifiedLevelZeroHolds
import Definitions.hex_1d.hex_9f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeFamilyOfGappedMultiplicity
import Definitions.hex_a1.hex_47.Def_Formalism_SharpRestriction_GlobalSchurBounds_TuSizeOfRealPlaceSecondLayer
import Theorems.hex_4b.hex_bd.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_siegel_mass_ratio_family
import Theorems.hex_31.hex_5d.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_volume_eq_mass_rank_two
import Theorems.hex_8e.hex_ce.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_volume_mass_of_genus_rank
import Theorems.hex_59.hex_68.Thm_Formalism_L2_GlobalTheoryTheory_LemB_second_branch_all_members
import Theorems.hex_9a.hex_bc.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_lower_slope_inequality_family
import Theorems.hex_83.hex_05.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_slope_inequality_family_four
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_25.hex_05.Thm_Formalism_MainNotions_Closed_of_all
import Theorems.hex_f5.hex_ab.Thm_Formalism_MainNotions_GappedMultiplicityBounds_explicit_bound_family
import Theorems.hex_f0.hex_a4.Thm_Formalism_MainNotions_Pk_EvD_of_all
import Theorems.hex_4e.hex_9f.Thm_Formalism_MainNotions_RT_hI_tied
import Theorems.hex_af.hex_97.Thm_Formalism_MainNotions_RT_slope_free_branch_family
import Theorems.hex_c7.hex_49.Thm_Formalism_MainNotions_StandardLattice_volumeMass_of_unfolding
import Theorems.hex_13.hex_88.Thm_Formalism_MainNotions_family_conditions_of_layer_two
import Theorems.hex_c6.hex_4b.Thm_Formalism_MainNotions_family_property_mono
import Theorems.hex_15.hex_0c.Thm_Formalism_MainNotions_freeTT_holds
import Theorems.hex_00.hex_a6.Thm_Formalism_MainNotions_ramified_level_zero_holds
import Theorems.hex_a5.hex_15.Thm_Formalism_MainNotions_slopeLineT_holds
import Theorems.hex_74.hex_32.Thm_Formalism_MainNotions_tCV_of_ties
import Theorems.hex_ad.hex_f3.Thm_PI_IntegralAtBasePointLattice_integral_at_t0_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory Formalism.MainNotions.RT
variable {eps : ℝ}
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace Formalism.MainNotions
namespace Wire
theorem _root_.solution (𝒞 : FamClass) (tie : Closed 𝒞 fun Fm _ => RealPlaceSecondLayerConditions Fm)
    (hU : ∀ D, MassRatioUnderVolume D) (hG : ∀ D, GenusMassVolumes.GenusMassAt D 2) :
    Wire.FamGLmin 𝒞 4 where
  h2b := Closed.of_all fun Fm _ => GenusMassVolumes.siegel_mass_ratio_family Fm
  h2v := tie.imp fun Fm _ _ t => family_property_mono (family_conditions_of_layer_two Fm t).1 fun D hT =>
    GenusMassVolumes.volume_eq_mass_rank_two D (StandardLattice.volumeMass_of_unfolding D (hU D hT)) (GenusMassVolumes.volume_mass_of_genus_rank D 2 hT (hG D))
  h3 := Closed.of_all fun Fm _ => GappedMultiplicityBounds.explicit_bound_family Fm
  hZa := Closed.of_all fun Fm _ => TraceIntegrality.lower_slope_inequality_family Fm
  hZb := Closed.of_all fun Fm _ => TraceIntegrality.slope_inequality_family_four Fm
  tCV := tie.imp fun Fm _ _ t => tCV_of_ties Fm (family_conditions_of_layer_two Fm t).2.1
  hW := tie.imp fun Fm _ _ t =>
    (slope_free_branch_family Fm (family_conditions_of_layer_two Fm t).2.2 freeTT_holds slopeLineT_holds LemB.second_branch_all_members).1
  hμ := tie.imp fun Fm _ _ t =>
    (slope_free_branch_family Fm (family_conditions_of_layer_two Fm t).2.2 freeTT_holds slopeLineT_holds LemB.second_branch_all_members).2.1
  hI := tie.imp fun Fm _ _ t => hI_tied Fm (family_conditions_of_layer_two Fm t).2.2 PI.IntegralAtBasePointLattice.integral_at_t0_lattice
  hR := tie.imp fun Fm _ _ t => ramified_level_zero_holds Fm (family_conditions_of_layer_two Fm t).2.2
  hB := tie.imp fun Fm _ _ t =>
    (slope_free_branch_family Fm (family_conditions_of_layer_two Fm t).2.2 freeTT_holds slopeLineT_holds LemB.second_branch_all_members).2.2
end Wire
end Formalism.MainNotions
