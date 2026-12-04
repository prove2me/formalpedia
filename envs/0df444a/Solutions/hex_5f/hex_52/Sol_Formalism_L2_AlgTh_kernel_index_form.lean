-- Prove2me | solution 1 for Formalism.L2.AlgTh.kernel_index_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:01:53.656411+00:00
-- url     : https://prove2.me/submissions/108d2b25-cd89-4443-b96b-bd63b061c0bc

import Definitions.hex_02.hex_da.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_LinearSubstitutionDiagonal
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_9e.hex_a5.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KernelIndexForm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ce.hex_00.Thm_Formalism_L2_AlgTh_KerA_image_reps
import Theorems.hex_16.hex_23.Thm_Formalism_L2_AlgTh_KerA_mem_killIn
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_8f.hex_1b.Thm_Formalism_L2_Ker_hatS_ind
import Theorems.hex_a1.hex_32.Thm_Formalism_L2_Ker_heisHyp_of
import Theorems.hex_8d.hex_03.Thm_Formalism_L2_Ker_repsOf_spec
import Theorems.hex_7f.hex_71.Thm_Formalism_L2_Ker_sum_reps_eq
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_e1.hex_e6.Thm_Formalism_L2_Th1_B_ParE_hsU
import Theorems.hex_cd.hex_1d.Thm_Formalism_L2_Th1_E_OperatorUThetaLemmas_opU_const_mul
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_b6.hex_20.Thm_Formalism_L2_Th1_H_Inv_opU_const_mul
import Theorems.hex_26.hex_88.Thm_Formalism_L2_Th1_H_Inv_opU_finset_sum
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_35.hex_32.Thm_Formalism_L2_Th1_H_semicharacterHom
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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
open scoped BigOperators ComplexConjugate
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (IsReps opU sumU fixedBy semicharacterHom)
open Formalism.L2.Col (Fields Sp HomE IsSdLat)
open Formalism.L2.Ker (Amb VCx LamC BC AC HV alV embH volC repsOf xiInd xiS hatS indL)
namespace Formalism.L2.AlgTh
theorem _root_.solution : KerIndForm := by
  intro X A a b S N N' c x hN hN' hLa hc hvol m₁ m₂ hcop hkill S₁ S₂ h1 h2 z
  classical
  obtain ⟨-, -, -, -, hall⟩ := Formalism.L2.Ker.heisHyp_of A a b S hLa
  obtain ⟨hfix, hcc⟩ := hall N N' hN hN'
  obtain ⟨hsplit, hi1, hi2, -⟩ := hcc c hc
  obtain ⟨hH, -, hB, -, -, -⟩ := hsplit
  have hSA := Formalism.L2.Ker.repsOf_spec _ _ hi1
  have hSB := Formalism.L2.Ker.repsOf_spec _ _ hi2
  set H : Formalism.L2.Th1.H.Sesq (VCx X.Tau a b) := HV A.sc with hHdef
  set α : VCx X.Tau a b → ℂ := alV A.d A.sc with hαdef
  set Λ := LamC (X.embC A.σ₀) A.δ A.AA N N' with hΛdef
  set B := BC (X.embC A.σ₀) A.δ A.AA S N N' c with hBdef
  set SA := repsOf B (Λ ⊓ AC (X.embC A.σ₀) A.δ A.AA S N N' c) with hSAdef
  set SB := repsOf Λ B with hSBdef
  set e := A.e a b N N' with hedef
  set s := embH (X.embC A.σ₀) A.δ (A.liftW S N N' c x) with hsdef
  set vol := volC A.AA S N N' with hvoldef

  have hsplitSum : ∀ w, (∑ y ∈ SB, α y * opU H y e w) = ∑ y ∈ S₁, α y * opU H y (sumU H α S₂ e) w := by
    intro w
    obtain ⟨hI, hinj⟩ := KerA.image_reps B Λ m₁ m₂ hcop hkill S₁ S₂ h1 h2
    have hinv : ∀ x ∈ B, ∀ m ∈ B, m ∈ Λ → α (x + m) * opU H (x + m) e w = α x * opU H x e w := by
      intro x hx m hmB hmΛ
      rw [← semicharacterHom _ H hH B α hB x hx m hmB e w]
      congr 2
      funext v
      exact hfix m hmΛ v
    rw [Formalism.L2.Ker.sum_reps_eq hSB hI (fun y => α y * opU H y e w) hinv,
      Finset.sum_image (fun q hq q' hq' h => hinj hq hq' h), Finset.sum_product]
    refine Finset.sum_congr rfl fun y₁ hy₁ => ?_
    have hsU : sumU H α S₂ e = fun v => ∑ y₂ ∈ S₂, α y₂ * opU H y₂ e v := rfl
    rw [hsU, Formalism.L2.Th1.H.Inv.opU_finset_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ hy₂ => ?_
    have hy₁B : y₁ ∈ B := (KerA.mem_killIn.1 (h1.1 y₁ hy₁)).1
    have hy₂B : y₂ ∈ B := (KerA.mem_killIn.1 (h2.1 y₂ hy₂)).1
    exact (semicharacterHom _ H hH B α hB y₁ hy₁B y₂ hy₂B e w).symm

  have hxiS : xiS H α vol SA SB (indL B) e =
      fun w => (((Real.sqrt vol : ℝ) : ℂ)⁻¹ * (((vol : ℝ) : ℂ) / (SA.card : ℂ))) * ∑ y ∈ SB, α y * opU H y e w := by
    funext w
    simp only [xiS, sumU]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Formalism.L2.Ker.hatS_ind H hH α B _ hB vol SA hSA (hSB.1 y hy)]
    ring
  have hth : A.thInd S N N' c x z = ((Real.sqrt vol : ℝ) : ℂ)⁻¹ * xiInd H α vol B SA SB e s z := rfl
  rw [hth]
  simp only [xiInd]
  rw [hxiS, Formalism.L2.Th1.H.Inv.opU_const_mul]
  have hF : (fun w => ∑ y ∈ SB, α y * opU H y e w) = fun w => ∑ y ∈ S₁, α y * opU H y (sumU H α S₂ e) w :=
    funext hsplitSum
  rw [hF, Formalism.L2.Th1.H.Inv.opU_finset_sum]
  have hT : ∑ i ∈ S₁, opU H (-s) (fun w => α i * opU H i (sumU H α S₂ e) w) z =
      ∑ y ∈ S₁, α y * opU H (-s) (opU H y (sumU H α S₂ e)) z := by
    refine Finset.sum_congr rfl fun y _ => ?_
    exact Formalism.L2.Th1.H.Inv.opU_const_mul H (-s) (α y) _ z
  rw [hT]
  set T := ∑ y ∈ S₁, α y * opU H (-s) (opU H y (sumU H α S₂ e)) z
  set r : ℂ := ((Real.sqrt vol : ℝ) : ℂ) with hr
  have hr0 : r ≠ 0 := by
    rw [hr]; exact_mod_cast (Real.sqrt_pos.2 hvol).ne'
  have hrr : r * r = ((vol : ℝ) : ℂ) := by
    rw [hr, ← Complex.ofReal_mul, Real.mul_self_sqrt hvol.le]
  have h1' : r⁻¹ * (α s * (r⁻¹ * (((vol : ℝ) : ℂ) / (SA.card : ℂ)) * T)) =
      (r⁻¹ * r⁻¹ * (r * r)) * ((SA.card : ℂ)⁻¹ * α s * T) := by
    rw [hrr]; ring
  have h2' : r⁻¹ * r⁻¹ * (r * r) = 1 := by field_simp
  rw [h1', h2', one_mul]
end Formalism.L2.AlgTh
