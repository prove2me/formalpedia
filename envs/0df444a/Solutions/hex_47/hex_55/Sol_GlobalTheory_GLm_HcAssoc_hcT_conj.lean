-- Prove2me | solution 1 for GlobalTheory.GLm.HcAssoc.hcT_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:50:10.988309+00:00
-- url     : https://prove2.me/submissions/bac23933-71db-47be-b201-287d69a4be05

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
import Definitions.hex_7f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicProductExtendedByZeroAssoc
import Theorems.hex_95.hex_d8.Thm_GlobalTheory_GLm_HcAssoc_toG_coe
import Theorems.hex_b2.hex_02.Thm_GlobalTheory_GLm_HcAssoc_coe_toG
import Theorems.hex_f9.hex_c4.Thm_GlobalTheory_GLm_HcAssoc_toG_mul
import Theorems.hex_b2.hex_fe.Thm_GlobalTheory_GLm_HcAssoc_sum_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_54.hex_bf.Thm_GlobalTheory_GLm_ParBasic_blkM_eq
import Theorems.hex_12.hex_e6.Thm_GlobalTheory_GLm_ParBasic_blkM_mul
import Theorems.hex_cb.hex_ef.Thm_GlobalTheory_GLm_ParBasic_br_blkM
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_GLm_ParBasic_inPar_blkM
import Theorems.hex_20.hex_21.Thm_GlobalTheory_GLm_ParBasic_isUnit_blkM
import Theorems.hex_e3.hex_50.Thm_GlobalTheory_GLm_ParBasic_tl_blkM
import Theorems.hex_63.hex_33.Thm_GlobalTheory_T_blockParabolic_unitriangular_subgroups_GLnPrimeField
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
noncomputable section
namespace GlobalTheory.GLm.HcAssoc
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
private lemma blkM_one_zero_one {a b : ℕ} : ParBasic.blkM (1 : Mt g a) 0 (1 : Mt g b) = 1 := by
  unfold ParBasic.blkM
  rw [Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
private lemma conj_lemma_2 {a b : ℕ} (A A' : Mt g a) (D D' : Mt g b) {z : Mt g (a + b)} (hz : InPar a z) :
    InPar a (ParBasic.blkM A' 0 D' * z * ParBasic.blkM A 0 D) ∧
      tl a (ParBasic.blkM A' 0 D' * z * ParBasic.blkM A 0 D) = A' * tl a z * A ∧
      br a b (ParBasic.blkM A' 0 D' * z * ParBasic.blkM A 0 D) = D' * br a b z * D := by
  rw [← ParBasic.blkM_eq hz]
  simp only [ParBasic.blkM_mul, ParBasic.tl_blkM, ParBasic.br_blkM, and_true]
  exact ParBasic.inPar_blkM _ _ _
private lemma exists_blockDiagonal_unit_with_inv {a b : ℕ} (h₁ : Gn g a) (h₂ : Gn g b) : ∃ s : Gn g (a + b),
    (s : Mt g (a + b)) = ParBasic.blkM (h₁ : Mt g a) 0 (h₂ : Mt g b) ∧
      ((s⁻¹ : Gn g (a + b)) : Mt g (a + b)) =
        ParBasic.blkM ((h₁⁻¹ : Gn g a) : Mt g a) 0 ((h₂⁻¹ : Gn g b) : Mt g b) := by
  have hsu : IsUnit (ParBasic.blkM (h₁ : Mt g a) 0 (h₂ : Mt g b)) :=
    (ParBasic.isUnit_blkM _ _ _).2 ⟨h₁.isUnit, h₂.isUnit⟩
  have htu : IsUnit (ParBasic.blkM ((h₁⁻¹ : Gn g a) : Mt g a) 0 ((h₂⁻¹ : Gn g b) : Mt g b)) :=
    (ParBasic.isUnit_blkM _ _ _).2 ⟨h₁⁻¹.isUnit, h₂⁻¹.isUnit⟩
  refine ⟨toG (ParBasic.blkM (h₁ : Mt g a) 0 (h₂ : Mt g b)), coe_toG hsu, ?_⟩
  have hts : toG (ParBasic.blkM ((h₁⁻¹ : Gn g a) : Mt g a) 0 ((h₂⁻¹ : Gn g b) : Mt g b)) *
      toG (ParBasic.blkM (h₁ : Mt g a) 0 (h₂ : Mt g b)) = 1 := by
    apply Units.ext
    rw [Units.val_mul, coe_toG htu, coe_toG hsu, ParBasic.blkM_mul, Units.val_one, Units.inv_mul,
      Units.inv_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    exact blkM_one_zero_one
  rw [← eq_inv_of_mul_eq_one_left hts, coe_toG htu]
private lemma conj_indicator_inPar_eq {a b : ℕ} (Φ : Gn g a → Gn g b → ℂ) (h₁ : Gn g a) (h₂ : Gn g b) (s z : Gn g (a + b))
    (hsv : (s : Mt g (a + b)) = ParBasic.blkM (h₁ : Mt g a) 0 (h₂ : Mt g b))
    (hinv : ((s⁻¹ : Gn g (a + b)) : Mt g (a + b)) =
      ParBasic.blkM ((h₁⁻¹ : Gn g a) : Mt g a) 0 ((h₂⁻¹ : Gn g b) : Mt g b)) :
    (if InPar a (z : Mt g (a + b)) then
      Φ (h₁⁻¹ * toG (tl a (z : Mt g (a + b))) * h₁) (h₂⁻¹ * toG (br a b (z : Mt g (a + b))) * h₂) else 0) =
    (if InPar a ((s⁻¹ * z * s : Gn g (a + b)) : Mt g (a + b)) then
      Φ (toG (tl a ((s⁻¹ * z * s : Gn g (a + b)) : Mt g (a + b))))
        (toG (br a b ((s⁻¹ * z * s : Gn g (a + b)) : Mt g (a + b)))) else 0) := by
  have e : ((s⁻¹ * z * s : Gn g (a + b)) : Mt g (a + b)) =
      ParBasic.blkM ((h₁⁻¹ : Gn g a) : Mt g a) 0 ((h₂⁻¹ : Gn g b) : Mt g b) * (z : Mt g (a + b)) *
        ParBasic.blkM (h₁ : Mt g a) 0 (h₂ : Mt g b) := by
    rw [Units.val_mul, Units.val_mul, hinv, hsv]
  by_cases hz : InPar a (z : Mt g (a + b))
  · obtain ⟨u1, u2⟩ := (GlobalTheory.T.blockParabolic_unitriangular_subgroups_GLnPrimeField g a b (a + b) rfl).2.2.1 z hz
    obtain ⟨c1, c2, c3⟩ := conj_lemma_2 (h₁ : Mt g a) ((h₁⁻¹ : Gn g a) : Mt g a) (h₂ : Mt g b)
      ((h₂⁻¹ : Gn g b) : Mt g b) hz
    rw [e, if_pos hz, if_pos c1, c2, c3, toG_mul (h₁⁻¹.isUnit.mul u1) h₁.isUnit, toG_mul h₁⁻¹.isUnit u1,
      toG_mul (h₂⁻¹.isUnit.mul u2) h₂.isUnit, toG_mul h₂⁻¹.isUnit u2]
    simp only [toG_coe]
  · have hw : ¬ InPar a ((s⁻¹ * z * s : Gn g (a + b)) : Mt g (a + b)) := by
      intro hw
      apply hz
      have e2 : (z : Mt g (a + b)) = ParBasic.blkM (h₁ : Mt g a) 0 (h₂ : Mt g b) *
          ((s⁻¹ * z * s : Gn g (a + b)) : Mt g (a + b)) *
            ParBasic.blkM ((h₁⁻¹ : Gn g a) : Mt g a) 0 ((h₂⁻¹ : Gn g b) : Mt g b) := by
        rw [← hinv, ← hsv, ← Units.val_mul, ← Units.val_mul]
        congr 1
        group
      rw [e2]
      exact (conj_lemma_2 _ _ _ _ hw).1
    rw [if_neg hz, if_neg hw]
end GlobalTheory.GLm.HcAssoc
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.HcAssoc
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm.HcAssoc
theorem _root_.solution {a b n : ℕ} (hn : n = a + b) (Φ : Gn g a → Gn g b → ℂ) (h₁ : Gn g a) (h₂ : Gn g b) :
    hcT a b (fun u v => Φ (h₁⁻¹ * u * h₁) (h₂⁻¹ * v * h₂)) n = hcT a b Φ n := by
  subst hn
  funext x
  obtain ⟨s, hsv, hinv⟩ := exists_blockDiagonal_unit_with_inv h₁ h₂
  have key := sum_conj
    (fun w : Gn g (a + b) => if InPar a (w : Mt g (a + b)) then
      Φ (h₁⁻¹ * toG (tl a (w : Mt g (a + b))) * h₁) (h₂⁻¹ * toG (br a b (w : Mt g (a + b))) * h₂) else 0)
    (fun w : Gn g (a + b) => if InPar a (w : Mt g (a + b)) then
      Φ (toG (tl a (w : Mt g (a + b)))) (toG (br a b (w : Mt g (a + b)))) else 0) s x
    (fun z => conj_indicator_inPar_eq Φ h₁ h₂ s z hsv hinv)
  beta_reduce at key
  unfold hcT
  beta_reduce
  rw [key]
end GlobalTheory.GLm.HcAssoc
