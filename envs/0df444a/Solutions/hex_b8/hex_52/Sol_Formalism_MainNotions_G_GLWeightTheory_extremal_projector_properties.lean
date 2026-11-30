-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.extremal_projector_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:15:01.413586+00:00
-- url     : https://prove2.me/submissions/0cc4c500-2d2b-4584-acc3-2247ef02cfc8

import Definitions.hex_64.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DegreeZeroWeightsBounded
import Definitions.hex_5c.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CommutatorTripleProductLeibniz
import Theorems.hex_00.hex_7e.Thm_Formalism_MainNotions_G_GLWeightTheory_casimirPowerW_zero
import Theorems.hex_e7.hex_9c.Thm_Formalism_MainNotions_G_GLWeightTheory_casimirPowerW_succ_apply
import Theorems.hex_63.hex_de.Thm_Formalism_MainNotions_G_GLWeightTheory_casimirPowerW_preserves_weight
import Theorems.hex_e4.hex_b8.Thm_Formalism_MainNotions_G_GLWeightTheory_projector_recursion_base
import Theorems.hex_94.hex_fc.Thm_Formalism_MainNotions_G_GLWeightTheory_casimirPowerW_comm_lower_apply
import Theorems.hex_cf.hex_f8.Thm_Formalism_MainNotions_G_GLWeightTheory_raising_casimirPower_commutator
import Theorems.hex_33.hex_16.Thm_Formalism_MainNotions_G_GLWeightTheory_rootWeight_entries_sum_zero
import Theorems.hex_08.hex_0a.Thm_Formalism_MainNotions_G_GLWeightTheory_casimirPowerW_vanishes_large
import Theorems.hex_3e.hex_ae.Thm_Formalism_MainNotions_G_GLWeightTheory_extremalProjector_apply
import Theorems.hex_63.hex_4c.Thm_Formalism_MainNotions_G_GLWeightTheory_extremalProjectorCoeff_zero
import Theorems.hex_b1.hex_98.Thm_Formalism_MainNotions_G_GLWeightTheory_extremalProjectorCoeff_succ
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_5e.hex_6a.Thm_Formalism_MainNotions_G_GLWeightTheory_gl_rep_shifts_weights
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution [CharZero K] {E : GLOps n K V} (hE : IsGLRep E) (c : Fin n) (L : ℕ) (hL : DegreeZeroWeightsBounded E L) (u : V)
    (hu0 : u ∈ weightSp E 0) (hu : ∀ a b : Fin n, a < c → b < c → E a b u = 0) :
    (∀ j, j < c → E j c (extremalProjector E c L u) = 0) ∧
    (∀ a b : Fin n, a < c → b < c → E a b (extremalProjector E c L u) = 0) ∧
    extremalProjector E c L u ∈ weightSp E 0 ∧
    ∃ w : Fin n → V, extremalProjector E c L u = u + ∑ i ∈ Finset.Iio c, E c i (w i) := by
  have hs := gl_rep_shifts_weights hE
  have hPP := projector_recursion_base hE c u hu0 hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    have hjc : j ≠ c := ne_of_lt hj
    have htop : casimirPower E c (Iio c) L (E j c u) = 0 := by
      refine casimirPowerW_vanishes_large hs c L hL L 1 (0 + rootW j c) (E j c u) (hs j c 0 u hu0) ?_ ?_ (by omega)
      · simp only [zero_add, rootWeight_entries_sum_zero]
      · simp [rootW, hjc]
    rw [extremalProjector_apply, map_sum]
    have h1 : ∀ q ∈ range (L + 1), E j c (extremalProjectorCoeff K c.val q • casimirPower E c (Iio c) q u) =
        extremalProjectorCoeff K c.val q • casimirPower E c (Iio c) q (E j c u) +
          (extremalProjectorCoeff K c.val q * ((q : K) * (2 * ((0 : ℕ) : K) + (c.val : K) + (q : K)))) •
            casimirPower E c (Iio c) (q - 1) (E j c u) := by
      intro q _
      rw [map_smul, raising_casimirPower_commutator hE c j hj q 0 u hPP, smul_add, smul_smul]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_range_succ, htop, smul_zero, add_zero,
      Finset.sum_range_succ']
    have h2 : ∀ q ∈ range L, (extremalProjectorCoeff K c.val (q + 1) *
        (((q + 1 : ℕ) : K) * (2 * ((0 : ℕ) : K) + (c.val : K) + ((q + 1 : ℕ) : K)))) •
          casimirPower E c (Iio c) (q + 1 - 1) (E j c u) = - (extremalProjectorCoeff K c.val q • casimirPower E c (Iio c) q (E j c u)) := by
      intro q _
      rw [extremalProjectorCoeff_succ, Nat.add_sub_cancel, neg_smul]
    rw [Finset.sum_congr rfl h2, Finset.sum_neg_distrib]
    simp
  · intro a b ha hb
    rw [extremalProjector_apply, map_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [map_smul, casimirPowerW_comm_lower_apply hE c a b ha hb, hu a b ha hb, map_zero, smul_zero]
  · rw [extremalProjector_apply]
    exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (casimirPowerW_preserves_weight hs c _ q 0 u hu0)
  · refine ⟨fun i => ∑ q ∈ range L, extremalProjectorCoeff K c.val (q + 1) • casimirPower E c (Iio c) q (E i c u), ?_⟩
    rw [extremalProjector_apply, Finset.sum_range_succ', extremalProjectorCoeff_zero, casimirPowerW_zero, one_smul, Module.End.one_apply, add_comm]
    congr 1
    simp only [map_sum, map_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [casimirPowerW_succ_apply, Finset.smul_sum]
end Formalism.MainNotions.G.GLWeightTheory
