-- Prove2me | solution 1 for GlobalTheory.Amp.StabHaar.DD_pEl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:41:15.672745+00:00
-- url     : https://prove2.me/submissions/55ac8810-99b0-4c2c-a442-58e8a1597141

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_76.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormalStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_f3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerDilationWeightsDualIsotropicVector
import Theorems.hex_49.hex_e8.Thm_GlobalTheory_Amp_StabHaar_pw_e
import Theorems.hex_a6.hex_98.Thm_GlobalTheory_Amp_StabHaar_pw_w
import Theorems.hex_2d.hex_65.Thm_GlobalTheory_Amp_StabHaar_stabilizerDilationWeights_dualIsotropicVector
import Theorems.hex_da.hex_3d.Thm_GlobalTheory_Amp_StabHaar_DD_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_74.hex_0e.Thm_GlobalTheory_Amp_Rad_cases3
import Theorems.hex_06.hex_ac.Thm_GlobalTheory_Amp_Rad_herm_Hb
import Theorems.hex_5c.hex_20.Thm_GlobalTheory_Amp_Rad_pEl_ee
import Theorems.hex_10.hex_c7.Thm_GlobalTheory_Amp_Rad_pEl_es
import Theorems.hex_71.hex_e0.Thm_GlobalTheory_Amp_Rad_pEl_ew
import Theorems.hex_00.hex_a5.Thm_GlobalTheory_Amp_Rad_pEl_se
import Theorems.hex_b4.hex_a3.Thm_GlobalTheory_Amp_Rad_pEl_ss
import Theorems.hex_bf.hex_0d.Thm_GlobalTheory_Amp_Rad_pEl_sw
import Theorems.hex_0a.hex_b0.Thm_GlobalTheory_Amp_Rad_pEl_we
import Theorems.hex_7c.hex_7d.Thm_GlobalTheory_Amp_Rad_pEl_ws
import Theorems.hex_69.hex_1f.Thm_GlobalTheory_Amp_Rad_pEl_ww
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp Filter Topology
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.StabHaar
variable {k r : ℕ}
private theorem star_ofReal_zpow (ε : ℝ) (n : ℤ) : star ((ε : ℂ) ^ n) = (ε : ℂ) ^ n := by
  rw [star_zpow₀, Complex.star_def, Complex.conj_ofReal]
end GlobalTheory.Amp.StabHaar
end

set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp Filter Topology
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {k r : ℕ}
namespace GlobalTheory.Amp.StabHaar
theorem _root_.solution {ε : ℝ} (h : ε ≠ 0) (B : Fin r → Fin (k + 1) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ) :
    DD k r ε * pEl k r B S * (DD k r ε)⁻¹ = pEl k r (fun a i => (ε : ℂ) ^ ((r : ℤ) - a.val) * B a i)
      (Matrix.of fun a b => (ε : ℂ) ^ ((r : ℤ) - a.val) * S a b * (ε : ℂ) ^ ((r : ℤ) - b.val)) := by
  have hc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
  have hz : ∀ n : ℤ, (ε : ℂ) ^ n ≠ 0 := fun n => zpow_ne_zero n hc
  ext i j
  rw [DD_conj h]
  revert j
  refine Rad.cases3 (P := fun i => ∀ j, (ε : ℂ) ^ pw k r i * pEl k r B S i j * ((ε : ℂ) ^ pw k r j)⁻¹ =
    pEl k r (fun a i => (ε : ℂ) ^ ((r : ℤ) - a.val) * B a i)
      (Matrix.of fun a b => (ε : ℂ) ^ ((r : ℤ) - a.val) * S a b * (ε : ℂ) ^ ((r : ℤ) - b.val)) i j) ?_ ?_ ?_ i
  · intro a j
    refine Rad.cases3 (P := fun j => (ε : ℂ) ^ pw k r (eI k r a) * pEl k r B S (eI k r a) j * ((ε : ℂ) ^ pw k r j)⁻¹ =
      pEl k r (fun a i => (ε : ℂ) ^ ((r : ℤ) - a.val) * B a i)
        (Matrix.of fun a b => (ε : ℂ) ^ ((r : ℤ) - a.val) * S a b * (ε : ℂ) ^ ((r : ℤ) - b.val)) (eI k r a) j) ?_ ?_ ?_ j
    · intro b
      rw [Rad.pEl_ee, Rad.pEl_ee, pw_e, pw_e]
      by_cases hab : a = b
      · subst hab; simp [hz]
      · simp [hab]
    · intro n
      rw [Rad.pEl_ew, Rad.pEl_ew, pw_e, pw_w, zpow_zero, inv_one, mul_one, star_mul', star_ofReal_zpow]
      ring
    · intro b
      rw [Rad.pEl_es, Rad.pEl_es, pw_e, stabilizerDilationWeights_dualIsotropicVector, _root_.zpow_neg, inv_inv, Rad.herm_Hb, Rad.herm_Hb]
      have hsum : (∑ l, star ((ε : ℂ) ^ ((r : ℤ) - a.val) * B a l) *
          (Rad.sg k l * ((ε : ℂ) ^ ((r : ℤ) - b.val) * B b l))) =
          (ε : ℂ) ^ ((r : ℤ) - a.val) * (ε : ℂ) ^ ((r : ℤ) - b.val) * ∑ l, star (B a l) * (Rad.sg k l * B b l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [star_mul', star_ofReal_zpow]
        ring
      simp only [Matrix.of_apply]
      rw [hsum]
      ring
  · intro m j
    refine Rad.cases3 (P := fun j => (ε : ℂ) ^ pw k r (wI k r m) * pEl k r B S (wI k r m) j * ((ε : ℂ) ^ pw k r j)⁻¹ =
      pEl k r (fun a i => (ε : ℂ) ^ ((r : ℤ) - a.val) * B a i)
        (Matrix.of fun a b => (ε : ℂ) ^ ((r : ℤ) - a.val) * S a b * (ε : ℂ) ^ ((r : ℤ) - b.val)) (wI k r m) j) ?_ ?_ ?_ j
    · intro b
      rw [Rad.pEl_we, Rad.pEl_we]; simp
    · intro n
      rw [Rad.pEl_ww, Rad.pEl_ww, pw_w, pw_w]; simp
    · intro b
      rw [Rad.pEl_ws, Rad.pEl_ws, pw_w, stabilizerDilationWeights_dualIsotropicVector, _root_.zpow_neg, inv_inv, zpow_zero, one_mul]
      ring
  · intro a j
    refine Rad.cases3 (P := fun j => (ε : ℂ) ^ pw k r (esI k r a) * pEl k r B S (esI k r a) j * ((ε : ℂ) ^ pw k r j)⁻¹ =
      pEl k r (fun a i => (ε : ℂ) ^ ((r : ℤ) - a.val) * B a i)
        (Matrix.of fun a b => (ε : ℂ) ^ ((r : ℤ) - a.val) * S a b * (ε : ℂ) ^ ((r : ℤ) - b.val)) (esI k r a) j) ?_ ?_ ?_ j
    · intro b
      rw [Rad.pEl_se, Rad.pEl_se]; simp
    · intro n
      rw [Rad.pEl_sw, Rad.pEl_sw]; simp
    · intro b
      rw [Rad.pEl_ss, Rad.pEl_ss, stabilizerDilationWeights_dualIsotropicVector, stabilizerDilationWeights_dualIsotropicVector]
      by_cases hab : a = b
      · subst hab; simp [hz]
      · simp [hab]
end GlobalTheory.Amp.StabHaar
