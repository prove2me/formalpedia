-- Prove2me | solution 1 for GlobalTheory.DecGapBound.norm_Phi_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:54:14.641276+00:00
-- url     : https://prove2.me/submissions/a53044a0-3720-4949-8de8-73927492c645

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_e2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdLeadMinorDecay
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_51.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemUJsetOfKset
import Definitions.hex_b9.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DecGapOfFormula
import Theorems.hex_14.hex_c4.Thm_GlobalTheory_DecGapBound_det_exp_sq
import Theorems.hex_6f.hex_eb.Thm_GlobalTheory_DecGapBound_muInt_cast
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_57.hex_70.Thm_Formalism_REAL_rhoStd
import Theorems.hex_6c.hex_4e.Thm_GlobalTheory_MinorDecay_hs_nonneg
import Theorems.hex_35.hex_93.Thm_GlobalTheory_MinorDecay_prod_leadMinor_decay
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder
open GlobalTheory GlobalTheory.DecGapBound
namespace GlobalTheory.DecGapBound
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {h : ℝ}
    {X km : Matrix (Fin n) (Fin n) ℂ} (hlam : IsHCParam lam) (hgap : GapAtLeast ε lam h)
    (hX : inP ε X) (hk : km ∈ Kset ε) :
    ‖Phi lam (km⁻¹ * NormedSpace.exp X * km)‖ ≤ decHS h (rkR ε) (Real.sqrt (hs X)) := by
  obtain ⟨hpos, hprod⟩ := GlobalTheory.MinorDecay.prod_leadMinor_decay n ε lam h X km hlam hgap hX hk
  set Z := km⁻¹ * NormedSpace.exp X * km with hZ
  have hR : decHS h (rkR ε) (Real.sqrt (hs X)) = Real.exp (-(h / 8) * min (hs X)
      (Real.sqrt (hs X) / Real.sqrt (2 * ((min (univ.filter fun a => ε a = true).card
        (univ.filter fun a => ε a = false).card : ℕ) : ℝ)))) := by
    unfold GlobalTheory.Dec.decHS GlobalTheory.Count.rkR
    rw [Real.sq_sqrt (GlobalTheory.MinorDecay.hs_nonneg X)]
  rw [hR]
  refine le_trans (le_of_eq ?_) hprod

  have hre : ∀ (l : ℕ) (hl : l ≤ n), ‖leadMinor Z l hl‖ = (leadMinor Z l hl).re := by
    intro l hl
    obtain ⟨h1, h2⟩ := hpos l hl
    set z := leadMinor Z l hl
    have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h2])
    rw [e, Complex.norm_real, Real.norm_of_nonneg h1.le, Complex.ofReal_re]
  have hinv : km⁻¹ * km = 1 :=
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_left_inverse ((Matrix.mem_unitaryGroup_iff').1 hk.1))
  have hdet2 : Z.det = (NormedSpace.exp X).det := by
    rw [hZ, Matrix.det_mul, Matrix.det_mul, mul_comm (km⁻¹.det), mul_assoc, ← Matrix.det_mul, hinv,
      Matrix.det_one, mul_one]
  rcases n with _ | m
  · simp [GlobalTheory.Dec.Phi]
  · show ‖Phi lam Z‖ = ∏ i : Fin m, (leadMinor Z (i.val + 1) (by omega)).re ^
      (-(lam i.castSucc - lam i.succ + 1))

    have hlast : ∀ hl : m + 1 ≤ m + 1, ‖leadMinor Z (m + 1) hl‖ = 1 := by
      intro hl
      rw [hre]
      obtain ⟨h1, h2⟩ := hpos (m + 1) hl
      have hdet : leadMinor Z (m + 1) hl = Z.det := by
        unfold leadMinor
        congr 1
      have hsq := det_exp_sq hX
      rw [← hdet2, ← hdet] at hsq
      have h3 := congrArg Complex.re hsq
      simp only [Complex.mul_re, h2, mul_zero, sub_zero, Complex.one_re] at h3
      nlinarith
    unfold GlobalTheory.Dec.Phi
    rw [norm_prod, Fin.prod_univ_castSucc]
    simp only [norm_zpow, Fin.val_last, Fin.coe_castSucc]
    rw [hlast, _root_.one_zpow, mul_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hre, ← Real.rpow_intCast]
    congr 1
    have hi : (i.castSucc : ℕ) + 1 < m + 1 := by simp
    have e : (⟨(i.castSucc : ℕ) + 1, hi⟩ : Fin (m + 1)) = i.succ := Fin.ext (by simp)
    simp only [GlobalTheory.Dec.sInt, dif_pos hi, e]
    push_cast
    rw [muInt_cast hlam, muInt_cast hlam]
    simp only [Formalism.QuantumDeterminants.rhoStd, Fin.coe_castSucc, Fin.val_succ]
    push_cast
    ring
end GlobalTheory.DecGapBound
