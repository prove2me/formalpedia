-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.substitute_pairing_key_leading_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:03:36.352509+00:00
-- url     : https://prove2.me/submissions/65e0b1f4-58f2-40e3-bb5f-2af854ad1d59

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_17.hex_e7.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_sum_ite_lt_castLE
import Theorems.hex_96.hex_a0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_two_le_rowPowerExponent
import Theorems.hex_73.hex_01.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_substitute_primal_top_variable
import Theorems.hex_90.hex_5b.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_substitute_even_normal_variable
import Theorems.hex_db.hex_c6.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_subst_odd_row_eq
import Theorems.hex_84.hex_8f.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_substitute_dual_odd_variable
import Theorems.hex_b0.hex_c1.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_uniformiser_variable_pow_split
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (hp : 2 ≤ p) (w : O) (Fr : Frames n' r) (hrk : r ≤ k) {g : Matrix (Fin k) (Fin k) (WF p n')}
    (hg : IsGLW g) (hn : Even n') (s : ℤ) (hs : ¬ Even s) (hA : RowsEvenTopsBefore Fr s) (l : Fin r) :
    subst p n' O w n' r g (pairingKey p O Fr g s l) = pairingKeyLeadingPart p w Fr hrk s l +
      MvPolynomial.map (algebraMap O (KK O)) (C (w ^ 2) * ∑ c : Fin k, if c.val < r then 0 else
        C (w ^ (rowPowerExponent p Fr s l.val - 2)) * X (posOf n' (Arow Fr s l.val), c) ^ rowPowerExponent p Fr s l.val *
          X (posOf n' s, c)) := by
  have e0 : pairingKeyLeadingPart p w Fr hrk s l = MvPolynomial.map (algebraMap O (KK O)) (∑ c : Fin k, if c.val < r then
      C w * (X (posOf n' (Arow Fr s l.val), c) ^ rowPowerExponent p Fr s l.val * X (posOf n' s, c)) else 0) := by
    rw [sum_ite_lt_castLE r k hrk (fun c => C w * (X (posOf n' (Arow Fr s l.val), c) ^ rowPowerExponent p Fr s l.val *
      X (posOf n' s, c))), ← Finset.mul_sum, map_mul, MvPolynomial.map_C]
    rfl
  rw [e0, ← map_add, Finset.mul_sum, ← Finset.sum_add_distrib, map_sum]
  unfold pairingKey
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, map_pow]
  by_cases hc : c.val < r
  · have hc' : c = Fin.castLE hrk ⟨c.val, hc⟩ := rfl
    rw [if_pos hc, if_pos hc, mul_zero, add_zero, subst_odd_row_eq w hg hn s hs c hc]
    conv_lhs => rw [hc', substitute_primal_top_variable w hrk hg hn _ (hA l.val l.isLt).1]
    simp only [map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X]
    rw [← hc']
    ring
  · rw [if_neg hc, if_neg hc, zero_add, substitute_dual_odd_variable w hg hn s hs c hc,
      substitute_even_normal_variable w hg hn _ (hA l.val l.isLt).1 c (Nat.le_of_not_lt hc)]
    have e3 : (C (w ^ 2) * (C (w ^ (rowPowerExponent p Fr s l.val - 2)) * X (posOf n' (Arow Fr s l.val), c) ^ rowPowerExponent p Fr s l.val *
        X (posOf n' s, c)) : MvPolynomial (TV n' k) O) =
        (C w * X (posOf n' (Arow Fr s l.val), c)) ^ rowPowerExponent p Fr s l.val * X (posOf n' s, c) := by
      rw [uniformiser_variable_pow_split w _ _ (two_le_rowPowerExponent hp Fr s l.val (hA l.val l.isLt).2.2)]
      ring
    rw [e3]
    simp only [map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X]
end Formalism.MainNotions.G.WittFrameLocaliserOrders
