-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.sum_prodQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:19:03.307133+00:00
-- url     : https://prove2.me/submissions/3537cb9a-3a40-4a7f-bb42-2e3fe276616d

import Definitions.hex_f3.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumPosOfPer
import Definitions.hex_49.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrameZeroStrictMono
import Theorems.hex_aa.hex_ef.Thm_Formalism_MainNotions_SelectionLemmas_Pf_Rj_add_first_frame_gap_le_last_frame_gap_add_Rj_succ
import Theorems.hex_98.hex_41.Thm_Formalism_MainNotions_SelectionLemmas_Pf_frame_zero_strict_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_72.hex_cb.Thm_Formalism_MainNotions_SelectionLemmas_Pf_fr_add_mul_period
import Theorems.hex_73.hex_d2.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_Rj_per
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
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (hX : X.Hyp p K) : ∏ j ∈ Finset.range X.F.J, X.Qc p K (j : ℤ) = p ^ n' := by
  unfold Dat.Qc
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  have key : ((∑ j ∈ Finset.range X.F.J, (X.F.fr ((j : ℤ) + 1) (r - 1) - X.F.fr (j : ℤ) (r - 1) +
      (X.Rj p K ((j : ℤ) + 1) : ℤ) - (X.Rj p K (j : ℤ) : ℤ)).toNat : ℕ) : ℤ) = n' := by
    push_cast
    have e : ∀ j ∈ Finset.range X.F.J, (((X.F.fr ((j : ℤ) + 1) (r - 1) - X.F.fr (j : ℤ) (r - 1) +
        (X.Rj p K ((j : ℤ) + 1) : ℤ) - (X.Rj p K (j : ℤ) : ℤ)).toNat : ℕ) : ℤ) =
        (fun i : ℕ => X.F.fr (i : ℤ) (r - 1) + (X.Rj p K (i : ℤ) : ℤ)) (j + 1) -
          (fun i : ℕ => X.F.fr (i : ℤ) (r - 1) + (X.Rj p K (i : ℤ) : ℤ)) j := by
      intro j _
      have h := Rj_add_first_frame_gap_le_last_frame_gap_add_Rj_succ hX (j : ℤ)
      have h0 := frame_zero_strict_mono hX (j : ℤ)
      rw [Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
    have tel := Finset.sum_range_sub (fun i : ℕ => X.F.fr (i : ℤ) (r - 1) + (X.Rj p K (i : ℤ) : ℤ)) X.F.J
    rw [Finset.sum_congr rfl e]
    refine tel.trans ?_
    have p1 := fr_add_mul_period hX.valid 0 (r - 1) 1
    have p2 := sum_Rj_per X p K hX.valid 0 1
    simp only [zero_add, one_mul] at p1 p2
    beta_reduce
    rw [p1, p2]
    push_cast
    ring
  exact_mod_cast key
end Formalism.MainNotions.SelectionLemmas.Pf
