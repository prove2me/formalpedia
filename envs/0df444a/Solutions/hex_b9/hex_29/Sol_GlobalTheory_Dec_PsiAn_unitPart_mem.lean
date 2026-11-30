-- Prove2me | solution 1 for GlobalTheory.Dec.PsiAn.unitPart_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:27:20.872941+00:00
-- url     : https://prove2.me/submissions/878d778f-5028-4ea0-a157-964595e34327

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_eb.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiHolomorphicNearPositiveMatricesAtOneStatement
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_64.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalytic
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_cf.hex_10.Thm_Formalism_REAL_indefinite_unitary_preserves_form
import Theorems.hex_9a.hex_06.Thm_GlobalTheory_Dec_posPart_eq_of_sq
import Theorems.hex_61.hex_9c.Thm_GlobalTheory_Dec_posPart_posDef_sq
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
open Matrix Filter Formalism.MainNotions.S Formalism.REAL
open scoped InnerProductSpace ComplexOrder ContDiff Topology Matrix.Norms.L2Operator MatrixOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.PsiAn
variable {n : ℕ}
namespace GlobalTheory.Dec.PsiAn
theorem _root_.solution {ε : Fin n → Bool} {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ UJset ε) :
    g * (posPart g)⁻¹ ∈ Kset ε := by
  have hJ : gᴴ * Jm ε * g = Jm ε := hg
  obtain ⟨hgJg, hgu⟩ := indefinite_unitary_preserves_form hJ
  obtain ⟨hpd, hsq⟩ := posPart_posDef_sq hgu
  set p := posPart g with hpdef
  set J := Jm ε with hJdef
  have hJJ : J * J = 1 := Jm_mul_self ε
  have hJH : Jᴴ = J := Jm_conjTranspose ε
  have hpH : pᴴ = p := hpd.1
  have hpdet : IsUnit p.det := (Matrix.isUnit_iff_isUnit_det p).1 hpd.isUnit
  have hpp : p * p⁻¹ = 1 := Matrix.mul_nonsing_inv p hpdet
  have hpp' : p⁻¹ * p = 1 := Matrix.nonsing_inv_mul p hpdet
  have hpinvH : (p⁻¹)ᴴ = p⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hpH]
  have hJu : IsUnit J := ⟨⟨J, J, hJJ, hJJ⟩, rfl⟩
  have hrpd : (J * p * J).PosDef := by
    have h1 := hpd.conjTranspose_mul_mul_same (B := J) (Matrix.mulVec_injective_iff_isUnit.2 hJu)
    rwa [hJH] at h1
  have hinv : (gᴴ * g)⁻¹ = J * gᴴ * g * J := by
    apply Matrix.inv_eq_left_inv
    calc J * gᴴ * g * J * (gᴴ * g) = J * gᴴ * (g * J * gᴴ) * g := by simp only [mul_assoc]
      _ = J * (gᴴ * J * g) := by rw [hgJg]; simp only [mul_assoc]
      _ = 1 := by rw [hJ, hJJ]
  have hr : J * p * J = p⁻¹ := by
    have e1 : (J * p * J) * (J * p * J) = (p⁻¹)ᴴ * p⁻¹ := by
      rw [hpinvH, ← Matrix.mul_inv_rev, hsq, hinv]
      calc J * p * J * (J * p * J) = J * p * (J * J) * p * J := by simp only [mul_assoc]
        _ = J * (p * p) * J := by rw [hJJ]; simp only [mul_assoc, mul_one]
        _ = J * gᴴ * g * J := by rw [hsq]; simp only [mul_assoc]
    have e2 : p⁻¹ * p⁻¹ = (p⁻¹)ᴴ * p⁻¹ := by rw [hpinvH]
    exact (posPart_eq_of_sq hrpd e1).symm.trans (posPart_eq_of_sq hpd.inv e2)
  have hpJ : p⁻¹ * J = J * p := by rw [← hr, mul_assoc, hJJ, mul_one]
  have hkk : (g * p⁻¹)ᴴ * (g * p⁻¹) = 1 := by
    rw [Matrix.conjTranspose_mul, hpinvH]
    calc p⁻¹ * gᴴ * (g * p⁻¹) = p⁻¹ * (gᴴ * g) * p⁻¹ := by simp only [mul_assoc]
      _ = 1 := by rw [← hsq]; simp only [mul_assoc]; rw [hpp, mul_one, hpp']
  have hkJk : (g * p⁻¹)ᴴ * J * (g * p⁻¹) = J := by
    rw [Matrix.conjTranspose_mul, hpinvH]
    calc p⁻¹ * gᴴ * J * (g * p⁻¹) = p⁻¹ * (gᴴ * J * g) * p⁻¹ := by simp only [mul_assoc]
      _ = J * (p * p⁻¹) := by rw [hJ, hpJ, mul_assoc]
      _ = J := by rw [hpp, mul_one]
  have hmem : g * p⁻¹ ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    Matrix.mem_unitaryGroup_iff'.2 (by rw [Matrix.star_eq_conjTranspose]; exact hkk)
  have hkk' : (g * p⁻¹) * (g * p⁻¹)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.1 hmem
  show g * p⁻¹ ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ g * p⁻¹ * J = J * (g * p⁻¹)
  refine ⟨hmem, ?_⟩
  calc g * p⁻¹ * J = g * p⁻¹ * ((g * p⁻¹)ᴴ * J * (g * p⁻¹)) := by rw [hkJk]
    _ = (g * p⁻¹ * (g * p⁻¹)ᴴ) * J * (g * p⁻¹) := by simp only [mul_assoc]
    _ = J * (g * p⁻¹) := by rw [hkk', one_mul]
end GlobalTheory.Dec.PsiAn
