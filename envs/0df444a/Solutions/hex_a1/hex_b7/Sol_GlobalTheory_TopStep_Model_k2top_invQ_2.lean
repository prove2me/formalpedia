-- Prove2me | solution 2 for GlobalTheory.TopStep.Model.k2top_invQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:42:53.236654+00:00
-- url     : https://prove2.me/submissions/c6b773c3-4971-4c8f-a004-896bdf85e64f

import Mathlib
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_b8.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelGroupNeTopNeBot
import Theorems.hex_2d.hex_82.Thm_GlobalTheory_TopStep_Model_locTop_invQ
import Theorems.hex_f6.hex_3f.Thm_GlobalTheory_TopStep_Model_repY_intQ
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d0.hex_b6.Thm_GlobalTheory_FramedForms_deco_smul
import Theorems.hex_54.hex_4e.Thm_GlobalTheory_FramedForms_fr_smul
import Theorems.hex_57.hex_16.Thm_GlobalTheory_TopStep_redGL_of_prinCong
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.TopStep GlobalTheory.TopStep.Model
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {m2 : ℕ} {u : Pr.Word}
namespace GlobalTheory.TopStep.Model
theorem _root_.solution (hm : R.m = m2 + 2) (hc : cst.Ok) (hD : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → 2 * cst.M ≤ cst.D P)
    (c : TopDepth R cst.M) {T : ChTh W sel mu u m2} (hT : TameFr T.top)
    (κ : GLQ X.E (R.N R.m) (QE sel (mu : Chr X.F X.E X.K))) (hκ : ∀ P, κ P ∈ prinCong _ P.1 c.1)
    (p : ChPt (R := R) sel mu u (m2 + 1)) (Y : Set (Sp X.E (R.N (m2 + 1)))) (p' : TopPt R sel mu u) :
    topDegreeKTwo W Ch sel mu cst T p Y (((1, 1, κ) : UF X.E (R.N R.m) × GLG X.E (R.N R.m) Pr.vGs × GLQ X.E (R.N R.m) _) • p') =
      topDegreeKTwo W Ch sel mu cst T p Y p' := by
  classical
  set a : UF X.E (R.N R.m) × GLG X.E (R.N R.m) Pr.vGs × GLQ X.E (R.N R.m) _ := (1, 1, κ) with ha
  have hdeco : (a • p').deco = p'.deco := by
    rw [GlobalTheory.FramedForms.deco_smul]
    exact one_smul _ _
  let κ' : GLQ X.E (R.N R.m) (rowSG Pr sel mu) := fun P =>
    if h : P.1 ∈ Pr.vGs then 1 else (κ ⟨P.1, (Finset.mem_union.mp P.2).resolve_left h⟩)⁻¹
  have hfr : frsF sel mu (a • p') = fun P => frsF sel mu p' P * (κ' P).1 := by
    funext P
    by_cases h : P.1 ∈ Pr.vGs
    · simp only [frsF, dif_pos h, κ', hdeco, OneMemClass.coe_one, mul_one]
    · simp only [frsF, dif_neg h, κ', GlobalTheory.FramedForms.fr_smul, ha, OneMemClass.coe_one, one_mul]
  have hred : ∀ P : rowSG Pr sel mu, redGL _ P.1 (κ' P) = 1 := by
    intro P
    by_cases h : P.1 ∈ Pr.vGs
    · simp only [κ', dif_pos h, map_one]
    · simp only [κ', dif_neg h, map_inv]
      have hk := hκ ⟨P.1, (Finset.mem_union.mp P.2).resolve_left h⟩
      exact inv_eq_one.2 (redGL_of_prinCong (n := R.N R.m) (P := P.1) c.pos hk)
  have hX : ∀ (hY : Y ∈ ybSet sel mu cst p.deco.1.N) x,
      XiTop Ch sel mu cst m2 p Y (a • p') x = XiTop Ch sel mu cst m2 p Y p' x := by
    intro hY x
    unfold XiTop
    rw [hdeco, hfr]
    congr 1
    refine Finset.prod_congr rfl fun P _ => ?_
    by_cases h : P.1 ∈ Pr.vGs
    · simp only [κ', dif_pos h, OneMemClass.coe_one, mul_one]
    · simp only [κ', dif_neg h]
      set k := κ ⟨P.1, (Finset.mem_union.mp P.2).resolve_left h⟩ with hk
      have e : inFr (frsF sel mu p P) (frsF sel mu p' P * (k⁻¹).1) x =
          k.1.toLinearMap ∘ₗ inFr (frsF sel mu p P) (frsF sel mu p' P) x := by
        apply LinearMap.ext
        intro v
        simp only [inFr, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [LinearEquiv.symm_apply_eq, LinearEquiv.mul_apply]
        show _ = frsF sel mu p' P (k.1.symm (k.1 _))
        rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
      rw [e]
      have hkm : k ∈ prinCong (R.N R.m) P.1 c.1 := hκ ⟨P.1, (Finset.mem_union.mp P.2).resolve_left h⟩
      exact locTop_invQ (P := P) (κ := k) hm hc h (hD P h) c hkm _ (repY_intQ p hY h)
  unfold topDegreeKTwo
  split_ifs with hY
  · rw [hfr, hdeco]
    unfold kerOf
    congr 1
    funext x
    rw [hX hY x, hT p.deco.1.N (frsF sel mu p) p'.deco.1.N (frsF sel mu p') _ x κ' ⟨p.deco.2.lat, p.deco.2.uni⟩
      ⟨p'.deco.2.lat, p'.deco.2.uni⟩ hred]
  · rfl
end GlobalTheory.TopStep.Model
