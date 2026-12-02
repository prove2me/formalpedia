-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:19:15.412029+00:00
-- url     : https://prove2.me/submissions/55b19bfa-5ae8-4335-9ce9-597e2a10d9a4

import Definitions.hex_71.hex_bd.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfDecompGlob
import Definitions.hex_44.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwDecomp
import Theorems.hex_17.hex_36.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_det_mem
import Theorems.hex_36.hex_f7.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_Int_adj
import Theorems.hex_a4.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_gen_mem
import Theorems.hex_ce.hex_09.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_sum_mem
import Theorems.hex_00.hex_85.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_sum_det
import Theorems.hex_58.hex_e1.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_single_mul_apply
import Theorems.hex_7d.hex_b4.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_mul_single_apply
import Theorems.hex_cd.hex_2c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_elim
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField
variable (O : Subring ℂ)
variable {O} {r : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (hL : bwD_Loc O) (N M : Matrix (Fin r) (Fin r) ℂ) (t : ℂ)
    (hM : bwD_Int O M) (hNM : N * M = 1) (htN : ∀ a b, t * N a b ∈ O)
    (j : Fin r) (av : Fin r → ℂ) (hav : ∀ k, av k ∈ O)
    (hcol : ∀ k, k ≠ j → ∀ a, N a k - N a j * av k ∈ O) :
    ∃ K₁ K₂ : Matrix (Fin r) (Fin r) ℂ, K₁ ∈ bwA_EO O r ∧ K₂ ∈ bwA_EO O r ∧ M.det ∈ O ∧ M.det ≠ 0 ∧
      N.det * M.det = 1 ∧ t * N.det ∈ O ∧
      N = K₁ * Matrix.diagonal (Function.update 1 j (M.det)⁻¹) * K₂ := by
  have hpN : N.det * M.det = 1 := by rw [← Matrix.det_mul, hNM, Matrix.det_one]
  have hp0 : M.det ≠ 0 := fun h => by rw [h, mul_zero] at hpN; exact zero_ne_one hpN
  have hadj : M.det • N = M.adjugate := by
    calc M.det • N = N * (M.det • (1 : Matrix (Fin r) (Fin r) ℂ)) := by rw [Matrix.mul_smul, Matrix.mul_one]
      _ = N * (M * M.adjugate) := by rw [Matrix.mul_adjugate]
      _ = M.adjugate := by rw [← Matrix.mul_assoc, hNM, Matrix.one_mul]

  obtain ⟨S, hS⟩ : ∃ S : Matrix (Fin r) (Fin r) ℂ,
      S = ∑ k ∈ Finset.univ.erase j, Matrix.single j k (av k) := ⟨_, rfl⟩
  have hX0 : ∀ k ∈ Finset.univ.erase j, ∀ k' ∈ Finset.univ.erase j,
      Matrix.single j k (av k) * Matrix.single j k' (av k') = 0 := by
    intro k hk k' _
    have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
    ext a b
    rw [bwD_single_mul_apply, Matrix.zero_apply]
    simp [Matrix.single_apply, hjk]
  have hSS : S * S = 0 := by
    rw [hS, Finset.sum_mul_sum]
    exact Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun b' hb' => hX0 b hb b' hb'
  have hCE : 1 + S ∈ bwA_EO O r := by
    rw [hS]
    exact bwD_sum_mem _ (fun k => Matrix.single j k (av k)) (fun k _ => bwD_gen_mem j k (hav k)) hX0
  have hdetC : (1 + S).det = 1 := by
    rw [hS]
    exact bwD_sum_det _ (fun k => Matrix.single j k (av k))
      (fun k hk => Matrix.det_transvection_of_ne j k (Finset.ne_of_mem_erase hk).symm (av k)) hX0
  have hCinv : (1 - S) * (1 + S) = 1 := by
    rw [sub_mul, one_mul, mul_add, mul_one, hSS, add_zero, add_sub_cancel_right]
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : Matrix (Fin r) (Fin r) ℂ, N₀ = N * (1 - S) := ⟨_, rfl⟩
  have hN₀C : N₀ * (1 + S) = N := by rw [hN₀, Matrix.mul_assoc, hCinv, Matrix.mul_one]
  have hdetN₀ : N₀.det = N.det := by
    have h := congrArg Matrix.det hN₀C
    rw [Matrix.det_mul, hdetC, mul_one] at h
    exact h
  have hN₀e : ∀ a b, N₀ a b = N a b - if b ∈ Finset.univ.erase j then N a j * av b else 0 := by
    intro a b
    rw [hN₀, mul_sub, mul_one, Matrix.sub_apply, hS, Finset.mul_sum, Matrix.sum_apply]
    simp only [bwD_mul_single_apply]
    rw [Finset.sum_ite_eq]

  have hint : ∀ s : ℂ, (∀ a, N a j * s ∈ O) →
      bwD_Int O (N₀ * Matrix.diagonal (Function.update (1 : Fin r → ℂ) j s)) := by
    intro s hs a b
    rw [Matrix.mul_diagonal, hN₀e]
    by_cases hb : b = j
    · rw [hb]; simpa using hs a
    · have h1 : Function.update (1 : Fin r → ℂ) j s b = 1 := by simp [hb]
      rw [h1, mul_one, if_pos (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩)]
      exact hcol b hb a
  have hdet : ∀ s : ℂ, (N₀ * Matrix.diagonal (Function.update (1 : Fin r → ℂ) j s)).det = N.det * s := by
    intro s
    rw [Matrix.det_mul, Matrix.det_diagonal, hdetN₀, Finset.prod_update_of_mem (Finset.mem_univ j)]
    simp
  have hpj : ∀ a, N a j * M.det ∈ O := by
    intro a
    have h := bwD_Int_adj hM a j
    rw [← hadj, Matrix.smul_apply, smul_eq_mul, mul_comm] at h
    exact h
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : Matrix (Fin r) (Fin r) ℂ,
      N₁ = N₀ * Matrix.diagonal (Function.update (1 : Fin r → ℂ) j M.det) := ⟨_, rfl⟩
  have hN₁I : bwD_Int O N₁ := by rw [hN₁]; exact hint _ hpj
  have hdetN₁ : N₁.det = 1 := by rw [hN₁, hdet, hpN]
  have hN₁E : N₁ ∈ bwA_EO O r :=
    bwD_elim hL N₁ hN₁I ⟨N₁.adjugate, bwD_Int_adj hN₁I, by rw [Matrix.adjugate_mul, hdetN₁, one_smul]⟩
  have hdd : Matrix.diagonal (Function.update (1 : Fin r → ℂ) j M.det) *
      Matrix.diagonal (Function.update (1 : Fin r → ℂ) j (M.det)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases h : i = j
    · rw [h]; simp [hp0]
    · simp [h]
  have htd : t * N.det ∈ O := by
    have h := bwD_det_mem (hint t fun a => by rw [mul_comm]; exact htN a j)
    rw [hdet, mul_comm] at h
    exact h
  refine ⟨N₁, 1 + S, hN₁E, hCE, bwD_det_mem hM, hp0, hpN, htd, ?_⟩
  rw [hN₁, Matrix.mul_assoc N₀, hdd, Matrix.mul_one, hN₀C]
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
