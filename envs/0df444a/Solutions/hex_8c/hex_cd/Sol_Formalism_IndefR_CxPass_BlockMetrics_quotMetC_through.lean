-- Prove2me | solution 1 for Formalism.IndefR.CxPass.BlockMetrics.quotMetC_through
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:58:50.632859+00:00
-- url     : https://prove2.me/submissions/f2d57582-db3d-4036-b16e-1d4a9414aa7f

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ea.hex_3a.Thm_Formalism_L2_DIV_quotRestrPosDef
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
namespace Formalism.IndefR.CxPass.BlockMetrics
open Formalism.L2.DIV
private theorem eq_of_mul_eq_mul_right_of_mulVec_surjective {a b c : ℕ} (X Y : Matrix (Fin a) (Fin b) ℂ) (P : Matrix (Fin b) (Fin c) ℂ)
    (hP : Function.Surjective P.mulVec) (h : X * P = Y * P) : X = Y := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  obtain ⟨u, rfl⟩ := hP v
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]
private theorem eq_of_mul_eq_mul_left_of_mulVec_injective {a b c : ℕ} (J : Matrix (Fin a) (Fin b) ℂ) (X Y : Matrix (Fin b) (Fin c) ℂ)
    (hJ : Function.Injective J.mulVec) (h : J * X = J * Y) : X = Y := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
  apply hJ
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]
end Formalism.IndefR.CxPass.BlockMetrics
namespace Formalism.IndefR.CxPass.BlockMetrics
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
section Gen
variable {α : Type} [CommRing α] [StarRing α]
end Gen
section Abs
variable {K : Type} [Field K] [StarRing K]
end Abs
section GlobalTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
end GlobalTheory
section BlkK
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
end BlkK
section AtPlace
variable {K : Type} [Field K] [NumberField K] [StarRing K]
end AtPlace
section Main
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
end Main
end Formalism.IndefR.CxPass.BlockMetrics
namespace Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
namespace In
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  (I : In K G Pl0 T m)
end In
end Formalism.IndefR.CxPass
end
end

set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass Formalism.IndefR.CxPass.BlockMetrics
open Formalism.L2.DIV
namespace Formalism.IndefR.CxPass.BlockMetrics
theorem _root_.solution {n m d d' : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef)
    (P : Matrix (Fin d) (Fin n) ℂ) (hP : Function.Surjective P.mulVec)
    (C : Matrix (Fin n) (Fin m) ℂ) (D : Matrix (Fin m) (Fin n) ℂ) (hDC : D * C = 1)
    (hE : (C * D)ᴴ * A = A * (C * D))
    (N : Matrix (Fin d) (Fin d) ℂ) (hN : P * (C * D) = N * P)
    (P' : Matrix (Fin d') (Fin m) ℂ) (hP' : Function.Surjective P'.mulVec)
    (J : Matrix (Fin d) (Fin d') ℂ) (hJ : Function.Injective J.mulVec)
    (hPC : P * C = J * P') :
    quotMetC P' (Cᴴ * A * C) = Jᴴ * quotMetC P A * J := by
  have hAu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hpd : (quotMetC P A).PosDef := (quotRestrPosDef n d A hA).1 P hP
  have hQu : IsUnit (P * A⁻¹ * Pᴴ).det := by
    have h1 := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
    unfold quotMetC at h1
    exact Matrix.isUnit_nonsing_inv_det_iff.mp h1
  have hCE : Cᴴ * (C * D)ᴴ = Cᴴ := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hDC,
      Matrix.conjTranspose_one, Matrix.one_mul]
  have hCD : Cᴴ * Dᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hDC, Matrix.conjTranspose_one]
  have hA' : (Cᴴ * A * C)⁻¹ = D * A⁻¹ * Dᴴ := by
    apply Matrix.inv_eq_right_inv
    calc Cᴴ * A * C * (D * A⁻¹ * Dᴴ) = Cᴴ * (A * (C * D)) * A⁻¹ * Dᴴ := by simp only [Matrix.mul_assoc]
      _ = Cᴴ * ((C * D)ᴴ * A) * A⁻¹ * Dᴴ := by rw [hE]
      _ = (Cᴴ * (C * D)ᴴ) * (A * A⁻¹) * Dᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hCE, Matrix.mul_nonsing_inv _ hAu, Matrix.mul_one, hCD]
  have hEA : A⁻¹ * (C * D)ᴴ = (C * D) * A⁻¹ := by
    calc A⁻¹ * (C * D)ᴴ = A⁻¹ * (C * D)ᴴ * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv _ hAu, Matrix.mul_one]
      _ = A⁻¹ * ((C * D)ᴴ * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (A * (C * D)) * A⁻¹ := by rw [hE]
      _ = (A⁻¹ * A) * (C * D) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (C * D) * A⁻¹ := by rw [Matrix.nonsing_inv_mul _ hAu, Matrix.one_mul]
  have hJP : J * P' * D = N * P := by rw [← hPC, Matrix.mul_assoc, hN]
  have hNJ : N * J = J := by
    apply eq_of_mul_eq_mul_right_of_mulVec_surjective _ _ P' hP'
    calc N * J * P' = N * (P * C) := by rw [Matrix.mul_assoc, hPC]
      _ = P * (C * D) * C := by rw [← Matrix.mul_assoc, ← hN]
      _ = P * C := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hDC, Matrix.mul_one]
      _ = J * P' := hPC
  have hNQ : P * A⁻¹ * Pᴴ * Nᴴ = N * (P * A⁻¹ * Pᴴ) := by
    calc P * A⁻¹ * Pᴴ * Nᴴ = P * A⁻¹ * (N * P)ᴴ := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = P * (A⁻¹ * (C * D)ᴴ) * Pᴴ := by rw [← hN, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = P * (C * D) * A⁻¹ * Pᴴ := by rw [hEA]; simp only [Matrix.mul_assoc]
      _ = N * (P * A⁻¹ * Pᴴ) := by rw [hN]; simp only [Matrix.mul_assoc]
  have hJQ : J * (P' * (D * A⁻¹ * Dᴴ) * P'ᴴ) * Jᴴ = N * (P * A⁻¹ * Pᴴ) * Nᴴ := by
    calc J * (P' * (D * A⁻¹ * Dᴴ) * P'ᴴ) * Jᴴ = (J * P' * D) * A⁻¹ * (J * P' * D)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = N * (P * A⁻¹ * Pᴴ) * Nᴴ := by
          rw [hJP, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hkey : P' * (D * A⁻¹ * Dᴴ) * P'ᴴ * (Jᴴ * (P * A⁻¹ * Pᴴ)⁻¹ * J) = 1 := by
    apply eq_of_mul_eq_mul_left_of_mulVec_injective J _ _ hJ
    calc J * (P' * (D * A⁻¹ * Dᴴ) * P'ᴴ * (Jᴴ * (P * A⁻¹ * Pᴴ)⁻¹ * J))
          = (J * (P' * (D * A⁻¹ * Dᴴ) * P'ᴴ) * Jᴴ) * (P * A⁻¹ * Pᴴ)⁻¹ * J := by simp only [Matrix.mul_assoc]
      _ = N * (P * A⁻¹ * Pᴴ * Nᴴ) * (P * A⁻¹ * Pᴴ)⁻¹ * J := by rw [hJQ]; simp only [Matrix.mul_assoc]
      _ = N * N * ((P * A⁻¹ * Pᴴ) * (P * A⁻¹ * Pᴴ)⁻¹) * J := by rw [hNQ]; simp only [Matrix.mul_assoc]
      _ = J * (1 : Matrix (Fin d') (Fin d') ℂ) := by
          rw [Matrix.mul_nonsing_inv _ hQu, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc, hNJ, hNJ]
  unfold quotMetC
  rw [hA']
  exact Matrix.inv_eq_right_inv hkey
end Formalism.IndefR.CxPass.BlockMetrics
