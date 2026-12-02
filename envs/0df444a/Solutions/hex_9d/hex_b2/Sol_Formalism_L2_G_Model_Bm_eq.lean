-- Prove2me | solution 1 for Formalism.L2.G.Model.Bm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:13:25.363206+00:00
-- url     : https://prove2.me/submissions/e15a15eb-04d3-4862-949e-30fb257823cc

import Definitions.hex_cd.hex_53.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_MemNablaLTwLetter
import Definitions.hex_86.hex_c1.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_MatQTwDet
import Definitions.hex_e6.hex_45.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_EdgeLatOfG
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LaTwTranspose
import Theorems.hex_29.hex_4f.Thm_Formalism_L2_G_Model_la_tw_mul
import Theorems.hex_1a.hex_ab.Thm_Formalism_L2_G_Model_la_tw_transpose
import Theorems.hex_47.hex_b6.Thm_Formalism_L2_G_Model_la_tw_inv
import Theorems.hex_de.hex_09.Thm_Formalism_L2_G_Model_lb_D_inv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b4.hex_41.Thm_Formalism_L2_G_Model_matQ_tw_det
import Theorems.hex_86.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_la_tw_det
import Theorems.hex_db.hex_3b.Thm_Formalism_MainNotions_G_LatticeSystems_lb_D_det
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
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
open Formalism.MainNotions.G.LatticeSystems (la_tw lb_D la_tw_det lb_D_det)
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
  {S : Type} [Fintype S] [DecidableEq S]
variable [Fact p.Prime]
namespace Formalism.L2.G.Model
theorem _root_.solution (hw : algebraMap O Kf w ≠ 0) (φ : WF p n' ≃+* W) (r : ℕ) {m : ℕ} (vec : S → Bool) (pos : S → Fin n')
    (hmat : Matrix (Fin (m + 1)) (Fin (m + 1)) Qq) (hh : IsUnit hmat.det)
    (g : Matrix (Fin (m + 1)) (Fin (m + 1)) (WF p n')) (hg : IsGLW g) (x : S) :
    Bm ι σ w φ r vec pos g x = (if vec x then algebraMap O Kf w else 1) •
      (Aa (vec x) (la_tw ι σ (pos x).val hmat)⁻¹ * Aa (vec x) (Mx ι σ w φ r pos hmat g x)) := by
  have hf : ∀ M : Matrix (Fin (m + 1)) (Fin (m + 1)) Qq, (la_tw ι σ (pos x).val M).det =
      (ι.comp ((σ ^ (pos x).val : Qq ≃+* Qq) : Qq →+* Qq)) M.det := fun M => by
    unfold la_tw
    exact (RingHom.map_det _ M).symm
  have hA := la_tw_det ι σ (pos x).val hmat hh
  have hQ := matQ_tw_det (ι := ι) (σ := σ) φ g hg (pos x).val
  have hQq : IsUnit (matQ (Qq := Qq) φ g).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [hf, h0, map_zero] at hQ
    exact not_isUnit_zero hQ
  have hMx : Mx ι σ w φ r pos hmat g x = la_tw ι σ (pos x).val hmat *
      ((la_tw ι σ (pos x).val (matQ φ g))⁻¹).transpose * lb_D (m + 1) r (algebraMap O Kf w) := by
    unfold Mx
    rw [la_tw_mul, la_tw_transpose, la_tw_inv _ _ hQq]
  have key1 : ∀ A Q D : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf, IsUnit A.det → IsUnit Q.det →
      ((A⁻¹)⁻¹).transpose * ((A * (Q⁻¹).transpose * D)⁻¹).transpose = Q * (D⁻¹).transpose := by
    intro A Q D hA hQ
    rw [Matrix.nonsing_inv_nonsing_inv _ hA, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv,
      Matrix.nonsing_inv_nonsing_inv _ (by rwa [Matrix.det_transpose]), Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hA, Matrix.transpose_one, one_mul]
  have key2 : ∀ A Q D : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf, IsUnit A.det →
      A⁻¹ * (A * (Q⁻¹).transpose * D) = (Q⁻¹).transpose * D := by
    intro A Q D hA
    rw [← mul_assoc, ← mul_assoc, Matrix.nonsing_inv_mul _ hA, one_mul]
  have hDinv := lb_D_inv (m + 1) r (algebraMap O Kf w) hw
  rw [hMx]
  ext c b
  cases hv : vec x
  · simp only [Bm, hv, Aa, Bool.false_eq_true, ↓reduceIte, one_smul]
    rw [key1 _ _ _ hA hQ, hDinv, Matrix.diagonal_transpose, Matrix.mul_diagonal, mul_comm]
  · simp only [Bm, hv, Aa, ↓reduceIte]
    rw [key2 _ _ _ hA, Matrix.smul_apply, smul_eq_mul]
    unfold lb_D
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    by_cases hb : b.val < r
    · have hb' : ¬ r ≤ b.val := by omega
      simp only [hb, hb', ↓reduceIte]
      rw [mul_comm (algebraMap O Kf w), mul_assoc, inv_mul_cancel₀ hw, mul_one, one_mul]
    · have hb' : r ≤ b.val := by omega
      simp only [hb, hb', ↓reduceIte, mul_one]
end Formalism.L2.G.Model
