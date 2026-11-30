-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.third_key_residue_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:05:35.700808+00:00
-- url     : https://prove2.me/submissions/6dd2af7c-586a-4fdb-a4e1-85bc0b4b2701

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_36.hex_b9.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_exists_residue_field_factor
import Theorems.hex_ab.hex_dd.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_residue_integral_primal_row
import Theorems.hex_9e.hex_23.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_twisted_pairing_eq_zero
import Theorems.hex_c7.hex_47.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_residue_exponent_shift
import Theorems.hex_d8.hex_1d.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_residue_twisted_row_eq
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
theorem _root_.solution [IsDiscreteValuationRing O] (S : UniformizedDVR p O) (Fr : Frames n' r) (hrk : r ≤ k)
    {g g' : Matrix (Fin k) (Fin k) (WF p n')} (hg : IsGLW g) (hg' : IsGLW g') (hn : Even n') (s : ℤ)
    (hs : ¬ Even s) (hA : RowsEvenTopsBefore Fr s) (l : Fin r) :
    MvPolynomial.map (IsLocalRing.residue O)
      (∑ c : Fin k, integralPrimalRow p n' O S.w r (g'⁻¹ * g) (Arow Fr s l.val) c ^ rowPowerExponent p Fr s l.val *
        dualRowIntegral S.w r g' g s c) = 0 := by
  have hφ : ((IsLocalRing.residue O).comp (algebraMap (WF p n') O)) (p : WF p n') = 0 := by
    rw [RingHom.comp_apply, map_natCast, IsLocalRing.residue_eq_zero_iff]
    exact S.p_mem
  obtain ⟨ι, hι⟩ := exists_residue_field_factor _ hφ
  have hι' : ∀ x, ι (WittVector.constantCoeff x) = IsLocalRing.residue O (algebraMap (WF p n') O x) := hι
  have : CharP (FF O) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
    have h := (IsLocalRing.residue_eq_zero_iff (p : O)).mpr S.p_mem
    rwa [map_natCast] at h)
  obtain ⟨t, ht⟩ := residue_exponent_shift n' (Arow Fr s l.val) s (hA l.val l.isLt).2.2
  have hh : (g'⁻¹ * g) * (g⁻¹ * g') = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc g, Matrix.mul_nonsing_inv _ hg, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ hg']
  have hαβ : ∀ i b' : Fin k, ∑ c : Fin k,
      (C (ι (WittVector.constantCoeff ((g'⁻¹ * g) i c))) : MvPolynomial (TV n' k) (FF O)) *
        C (ι (WittVector.constantCoeff ((g⁻¹ * g') c b'))) = if i = b' then 1 else 0 := by
    intro i b'
    have h3 : (C (ι (WittVector.constantCoeff (((g'⁻¹ * g) * (g⁻¹ * g')) i b'))) :
        MvPolynomial (TV n' k) (FF O)) = ∑ c : Fin k, C (ι (WittVector.constantCoeff ((g'⁻¹ * g) i c))) *
          C (ι (WittVector.constantCoeff ((g⁻¹ * g') c b'))) := by
      rw [Matrix.mul_apply, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, map_mul, map_mul]
    rw [← h3, hh, Matrix.one_apply]
    split_ifs <;> simp
  unfold rowPowerExponent
  rw [map_sum]
  refine (Finset.sum_congr rfl fun c _ => ?_).trans (twisted_pairing_eq_zero p hrk
    (fun i : Fin r => (X (posOf n' (Arow Fr s l.val), Fin.castLE hrk i) : MvPolynomial (TV n' k) (FF O)))
    (fun b' : Fin k => if b'.val < r then 0 else X (posOf n' s, b'))
    (fun i c => C (ι (WittVector.constantCoeff ((g'⁻¹ * g) i c))))
    (fun c b' => C (ι (WittVector.constantCoeff ((g⁻¹ * g') c b'))))
    ((Arow Fr s l.val) % (n' : ℤ)).toNat (s - Arow Fr s l.val).toNat hαβ (fun b' hb => if_pos hb))
  rw [map_mul, map_pow, residue_integral_primal_row S hrk _ _ c ι hι' ((Arow Fr s l.val) % (n' : ℤ)).toNat 0 (by simp),
    residue_twisted_row_eq S r g' g hn s hs c ι hι' _ t ht]
end Formalism.MainNotions.G.WittFrameLocaliserOrders
