-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.height_bound_of_weights
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:52:56.372523+00:00
-- url     : https://prove2.me/submissions/20360e94-d173-4716-9a1c-1fa64e240736

import Definitions.hex_6b.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EBeta
import Definitions.hex_26.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FrameChangePreservesMultidegree
import Theorems.hex_c5.hex_c0.Thm_Formalism_MainNotions_G_GLWeightTheory_frame_matrix_last_column
import Theorems.hex_45.hex_92.Thm_Formalism_MainNotions_G_GLWeightTheory_frame_matrix_mul_inverse
import Theorems.hex_0c.hex_8a.Thm_Formalism_MainNotions_G_GLWeightTheory_frame_evaluation_comp_change
import Theorems.hex_ea.hex_53.Thm_Formalism_MainNotions_G_GLWeightTheory_frame_change_preserves_multidegree
import Theorems.hex_c7.hex_61.Thm_Formalism_MainNotions_G_GLWeightTheory_last_column_weight_bound
import Theorems.hex_9e.hex_9e.Thm_Formalism_MainNotions_G_GLWeightTheory_frame_evaluation_monomial_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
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
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (hS : HSupp) (hC : HCop) : E1 := by
  intro R _ ι _ LL r _ S A hinj hA d G hG th hth hlt
  classical
  obtain ⟨hne, hrel⟩ := hC R ι r A hinj
  let k1 := Localization.Away ((matA R A).adjugate (lastIdx r) (lastIdx r))
  let ph : MvPolynomial (ι × Fin r) R →+* k1 := algebraMap _ k1
  let cc : Fin r → k1 := fun a => ph ((matA R A).adjugate a (lastIdx r))
  let u : k1 := IsLocalization.Away.invSelf ((matA R A).adjugate (lastIdx r) (lastIdx r))
  have hu : cc (lastIdx r) * u = 1 := IsLocalization.Away.mul_invSelf _
  have hg := frame_matrix_mul_inverse cc u hu
  have himg : ph G = frameCoordinateEvaluation LL S ph (embed_GL2_standard_swap cc) (frameMatrixInverse cc u)
      (eBeta LL S (ph.comp C) (embed_GL2_standard_swap cc) (frameMatrixInverse cc u) G) :=
    (RingHom.congr_fun (frame_evaluation_comp_change LL S ph _ _ hg) G).symm
  have hX : ∀ l, frameCoordinateEvaluation LL S ph (embed_GL2_standard_swap cc) (frameMatrixInverse cc u) (X (A l, lastIdx r)) =
      if l = lastIdx r then ph (detA (R := R) A) else 0 := by
    intro l
    have h1 : frameCoordinateEvaluation LL S ph (embed_GL2_standard_swap cc) (frameMatrixInverse cc u) (X (A l, lastIdx r)) =
        ∑ a, ph (X (A l, a)) * embed_GL2_standard_swap cc a (lastIdx r) := by
      simp [frameCoordinateEvaluation, (hA l).1, (hA l).2]
    rw [h1]
    simp only [frame_matrix_last_column]
    have h2 := congrFun (congrFun (Matrix.mul_adjugate (matA R A)) l) (lastIdx r)
    rw [Matrix.mul_apply] at h2
    have h3 := congrArg ph h2
    rw [map_sum] at h3
    simp only [map_mul] at h3
    refine h3.trans ?_
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · rw [mul_one]; rfl
    · rw [mul_zero, map_zero]
  have hdvd : ph (detA (R := R) A) ^ (th - degOther LL S A d).toNat ∣ ph G := by
    rw [himg, frame_evaluation_monomial_sum]
    apply Finset.dvd_sum
    intro m hm
    apply Dvd.dvd.mul_left
    by_cases h0 : ∀ l, l ≠ lastIdx r → m (A l, lastIdx r) = 0
    · have hb := last_column_weight_bound LL S A d m (frame_change_preserves_multidegree LL S _ _ _ d G hG m hm) h0
      have hw := hS R ι LL r S k1 (ph.comp C) _ _ hg G th hth m hm
      have hN : (th - degOther LL S A d).toNat ≤ m (A (lastIdx r), lastIdx r) := by omega
      refine (pow_dvd_pow _ hN).trans ?_
      have h5 := Finset.dvd_prod_of_mem
        (fun v => (frameCoordinateEvaluation LL S ph (embed_GL2_standard_swap cc) (frameMatrixInverse cc u) (X v)) ^ (m v))
        (Finset.mem_univ (A (lastIdx r), lastIdx r))
      simp only [hX, if_true] at h5
      exact h5
    · push Not at h0
      obtain ⟨l, hl, hml⟩ := h0
      rw [Finset.prod_eq_zero (Finset.mem_univ (A l, lastIdx r)) (by rw [hX, if_neg hl]; exact zero_pow hml)]
      exact dvd_zero _
  obtain ⟨z, hz⟩ := hdvd
  obtain ⟨⟨w, s⟩, hws⟩ := IsLocalization.surj
    (Submonoid.powers ((matA R A).adjugate (lastIdx r) (lastIdx r))) z
  obtain ⟨M, hM⟩ := s.2
  have hinj' : Function.Injective ph :=
    IsLocalization.injective k1 (powers_le_nonZeroDivisors_of_noZeroDivisors hne)
  have heq : G * ((matA R A).adjugate (lastIdx r) (lastIdx r)) ^ M =
      detA (R := R) A ^ (th - degOther LL S A d).toNat * w := by
    apply hinj'
    simp only at hws hM
    calc ph (G * ((matA R A).adjugate (lastIdx r) (lastIdx r)) ^ M)
        = ph G * ph (s : MvPolynomial (ι × Fin r) R) := by rw [map_mul, hM]
      _ = ph (detA (R := R) A) ^ (th - degOther LL S A d).toNat *
            (z * ph (s : MvPolynomial (ι × Fin r) R)) := by rw [hz, mul_assoc]
      _ = ph (detA (R := R) A) ^ (th - degOther LL S A d).toNat * ph w := congrArg _ hws
      _ = ph (detA (R := R) A ^ (th - degOther LL S A d).toNat * w) := by rw [map_mul, map_pow]
  exact (hrel.pow).dvd_of_dvd_mul_right ⟨w, heq⟩
end Formalism.MainNotions.G.GLWeightTheory
