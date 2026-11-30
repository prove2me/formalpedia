-- Prove2me | solution 1 for GlobalTheory.LieONB.expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:50:44.263945+00:00
-- url     : https://prove2.me/submissions/f90248f4-ca02-40a5-b8c0-ef967c0ab302

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasis
import Theorems.hex_b4.hex_b0.Thm_GlobalTheory_LieONB_sg_cases
import Theorems.hex_0e.hex_0c.Thm_GlobalTheory_LieONB_inG_iff
import Theorems.hex_b2.hex_c0.Thm_GlobalTheory_LieONB_coeff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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


section
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped InnerProductSpace
namespace GlobalTheory.LieONB
variable {n : ℕ}
private lemma smul_add_smul_mul_mul_smul_add_smul_of_mul_eq_zero (f : Fin n × Fin n → ℂ) (i j : Fin n) :
    (∑ z : Fin n × Fin n, if z.1 = i ∧ z.2 = j then f z else 0) = f (i, j) := by
  rw [Fintype.sum_eq_single (i, j)]
  · simp
  · intro z hz
    rw [if_neg]
    exact fun h => hz (Prod.ext h.1 h.2)
private lemma mulVec_fvec_eq_sum_uMap_smul_of_mem_Nset (f : Fin n × Fin n → ℂ) (i j : Fin n) :
    (∑ z : Fin n × Fin n, if z.2 = i ∧ z.1 = j then f z else 0) = f (j, i) := by
  rw [Fintype.sum_eq_single (j, i)]
  · simp
  · intro z hz
    rw [if_neg]
    exact fun h => hz (Prod.ext h.2 h.1)
end GlobalTheory.LieONB
end

set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.LieONB
variable {n : ℕ}
namespace GlobalTheory.LieONB
theorem _root_.solution (ε : Fin n → Bool) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) :
    X = ∑ z : Fin n × Fin n, ((((X * (bas ε z.1 z.2)ᴴ).trace).re : ℝ) : ℂ) • bas ε z.1 z.2 := by
  simp_rw [coeff ε hX]
  ext i j
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, bas, Matrix.add_apply, Matrix.single_apply, smul_add,
    Finset.sum_add_distrib, smul_ite, smul_zero]
  rw [smul_add_smul_mul_mul_smul_add_smul_of_mul_eq_zero, mulVec_fvec_eq_sum_uMap_smul_of_mem_Nset]
  obtain ⟨h1, h2⟩ := (inG_iff ε X).1 hX i j
  apply Complex.ext
  · simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_mul,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im, h1, h2]
    rcases sg_cases ε i with hi | hi <;> rcases sg_cases ε j with hj | hj <;> simp only [hi, hj] <;> ring
  · simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_mul,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im, h1, h2]
    rcases sg_cases ε i with hi | hi <;> rcases sg_cases ε j with hj | hj <;> simp only [hi, hj] <;> ring
end GlobalTheory.LieONB
