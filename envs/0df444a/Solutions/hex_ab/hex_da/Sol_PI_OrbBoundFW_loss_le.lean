-- Prove2me | solution 1 for PI.OrbBoundFW.loss_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:59:13.886255+00:00
-- url     : https://prove2.me/submissions/828d33a0-83d1-4fda-b0cb-bfb951cfefde

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_7d.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_LossLe
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
open PI PI.OrbBoundFW
variable {D : D7} {L : SizeData₂ D}
namespace PI.OrbBoundFW
theorem _root_.solution {X : Inst D L} {E : Ent D} (hS : Shape D L X E) {C6 C : ℝ} {K : Consts} {ce : ErrC}
    (hC : CLarge C6 C K ce) {p : ℕ} [Fact p.Prime] (h : OrbOK D p) (hp : (p : ℝ) ≤ L.sc.X'' D.R.n) {i : ℕ}
    (hi : i < D.R.m) (r : Pl D) :
    C * ((nP D p : ℝ) * (D.R.N i : ℝ) * (D.R.N (i + 1) : ℝ) * (Real.logb p (L.sc.a ^ 2) + 1)) ≤
      (nP D p : ℝ) * (D.R.N (i + 1 - 1) : ℝ) * (D.R.N (i + 1) : ℝ) *
          (Real.logb p (4 * (nP D p : ℝ) * Nm D * L.sc.a) + 1) +
        (K.dl1 * (nP D p : ℝ) * Nm D ^ 2 * Real.logb p (2 * L.sc.a) +
          K.dl2 * (topsOrb D p r : ℝ) * Real.logb p (2 * L.sc.a) ^ 2) := by
  have hi1 : i + 1 - 1 = i := by omega
  rw [hi1]
  have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast h.five
  have ha1 : 1 < L.sc.a := hS.xa.2
  have hpa : (p : ℝ) ≤ L.sc.a := hp.trans hS.xa.1
  have hlp : 0 < Real.log p := Real.log_pos (by linarith)
  have hla : Real.log p ≤ Real.log L.sc.a := Real.log_le_log (by linarith) hpa
  have hLa : 1 ≤ Real.logb p L.sc.a := by
    rw [Real.logb, le_div_iff₀ hlp]; linarith
  have hL2 : Real.logb p (L.sc.a ^ 2) = 2 * Real.logb p L.sc.a := by
    simp only [Real.logb, Real.log_pow]; push_cast; ring
  have hL2a : Real.logb p L.sc.a ≤ Real.logb p (2 * L.sc.a) :=
    Real.logb_le_logb_of_le (by linarith) (by linarith) (by linarith)
  have hmono : ∀ j j' : ℕ, j ≤ j' → (D.R.N j : ℝ) ≤ (D.R.N j' : ℝ) := by
    intro j j' hjj
    have : D.R.N j ≤ D.R.N j' := by
      simp only [Formalism.BasicNotions.Ranks.N]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hjj) _
    exact_mod_cast this
  have hNm : Nm D = (D.R.N D.R.m : ℝ) := rfl
  have hN0 : (D.R.N i : ℝ) ≤ Nm D := hNm ▸ hmono _ _ (by omega)
  have hN1 : (D.R.N (i + 1) : ℝ) ≤ Nm D := hNm ▸ hmono _ _ (by omega)
  have hk1 : (1 : ℝ) ≤ D.R.N 0 := by
    have : 1 ≤ D.R.N 0 := by
      simp only [Formalism.BasicNotions.Ranks.N]; have := D.R.m_add_three_le_k; omega
    exact_mod_cast this
  have hNm1 : (1 : ℝ) ≤ Nm D := hk1.trans (hNm ▸ hmono _ _ (Nat.zero_le _))
  have hn2 : (2 : ℝ) ≤ nP D p := by exact_mod_cast h.two
  have hN0p : (0 : ℝ) ≤ D.R.N i := Nat.cast_nonneg _
  have hN1p : (0 : ℝ) ≤ D.R.N (i + 1) := Nat.cast_nonneg _
  have hC0 := hC.nonneg
  have hprod : (nP D p : ℝ) * (D.R.N i : ℝ) * (D.R.N (i + 1) : ℝ) ≤ (nP D p : ℝ) * Nm D ^ 2 := by
    rw [mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hN0 hN1 hN1p (by linarith)) (by linarith)
  have hprod0 : 0 ≤ (nP D p : ℝ) * (D.R.N i : ℝ) * (D.R.N (i + 1) : ℝ) := by positivity

  have hL4 : Real.logb p L.sc.a ≤ Real.logb p (4 * (nP D p : ℝ) * Nm D * L.sc.a) := by
    apply Real.logb_le_logb_of_le (by linarith) (by linarith)
    have h21 : (2 : ℝ) * 1 ≤ (nP D p : ℝ) * Nm D := mul_le_mul hn2 hNm1 (by norm_num) (by linarith)
    nlinarith

  have hcl : C * (2 * Real.logb p L.sc.a + 1) ≤ (1 + K.dl1) * Real.logb p L.sc.a := by
    have e1 : C * (2 * Real.logb p L.sc.a + 1) ≤ 3 * C * Real.logb p L.sc.a := by
      nlinarith [mul_nonneg hC0 (sub_nonneg.2 hLa)]
    have e2 : 3 * C * Real.logb p L.sc.a ≤ (1 + K.dl1) * Real.logb p L.sc.a :=
      mul_le_mul_of_nonneg_right hC.dl1 (by linarith)
    linarith
  have hA : C * ((nP D p : ℝ) * (D.R.N i : ℝ) * (D.R.N (i + 1) : ℝ) * (Real.logb p (L.sc.a ^ 2) + 1)) ≤
      (nP D p : ℝ) * (D.R.N i : ℝ) * (D.R.N (i + 1) : ℝ) * ((1 + K.dl1) * Real.logb p L.sc.a) := by
    rw [hL2]
    have := mul_le_mul_of_nonneg_left hcl hprod0
    linarith
  have hB : (nP D p : ℝ) * (D.R.N i : ℝ) * (D.R.N (i + 1) : ℝ) * Real.logb p L.sc.a ≤
      (nP D p : ℝ) * (D.R.N i : ℝ) * (D.R.N (i + 1) : ℝ) * (Real.logb p (4 * (nP D p : ℝ) * Nm D * L.sc.a) + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hprod0
  have hD : K.dl1 * ((nP D p : ℝ) * (D.R.N i : ℝ) * (D.R.N (i + 1) : ℝ) * Real.logb p L.sc.a) ≤
      K.dl1 * ((nP D p : ℝ) * Nm D ^ 2 * Real.logb p (2 * L.sc.a)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hprod hL2a (by linarith) (by positivity)) hC.dl1nn
  have hT2 : 0 ≤ K.dl2 * (topsOrb D p r : ℝ) * Real.logb p (2 * L.sc.a) ^ 2 := by
    have := hC.dl2; positivity
  nlinarith [hA, hB, hD, hT2]
end PI.OrbBoundFW
