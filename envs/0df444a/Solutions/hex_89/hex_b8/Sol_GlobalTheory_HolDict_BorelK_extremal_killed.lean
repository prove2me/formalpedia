-- Prove2me | solution 1 for GlobalTheory.HolDict.BorelK.extremal_killed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:49:14.506164+00:00
-- url     : https://prove2.me/submissions/3d89f607-882b-4cd6-9165-82333d2c6ed5

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifiedDerivedActionIsLieActionStatement
import Definitions.hex_32.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalLowestKtypeKilledByCompactRoots
import Theorems.hex_f8.hex_01.Thm_GlobalTheory_HolDict_BorelK_orth_of_not_cdom
import Theorems.hex_82.hex_7c.Thm_GlobalTheory_HolDict_BorelK_stable_sSup
import Theorems.hex_03.hex_27.Thm_GlobalTheory_HolDict_BorelK_not_cdom
import Theorems.hex_d0.hex_a5.Thm_GlobalTheory_HolDict_BorelK_inner_dRepC
import Theorems.hex_f2.hex_ee.Thm_GlobalTheory_HolDict_BorelK_dRepC_diag
import Theorems.hex_c7.hex_3f.Thm_GlobalTheory_HolDict_BorelK_det_Jm
import Theorems.hex_6a.hex_1e.Thm_GlobalTheory_HolDict_BorelK_isWtOn_root
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_5c.hex_15.Thm_Formalism_IndefR_FWT_eps_revNeg
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_1b.hex_e0.Thm_GlobalTheory_HolDict_LieAct_inner_dRepC
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
import Theorems.hex_d4.hex_3c.Thm_GlobalTheory_T_complexifiedDerivedAction_isLieAction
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.SmVec.word_cons
attribute [local simp] GlobalTheory.SmVec.word_nil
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.HolDict.BorelK
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Mt n → (H →L[ℂ] H)}
private theorem mem_UJset_of_mem_Kset_divisor {g : Mt n} (hg : g ∈ Formalism.REAL.Kset ε) : g ∈ UJset ε := by
  obtain ⟨hu, hc⟩ := hg
  have hgg : gᴴ * g = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hu
  show gᴴ * Formalism.REAL.Jm ε * g = Formalism.REAL.Jm ε
  rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, hgg, Matrix.one_mul]
private theorem diagonal_exp_mem_Kset (φ : Fin n → ℝ) :
    Matrix.diagonal (fun b => Complex.exp ((φ b : ℂ) * Complex.I)) ∈ Formalism.REAL.Kset ε := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext b
    rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    simp
  · unfold Formalism.REAL.Jm
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext b
    ring
end GlobalTheory.HolDict.BorelK
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.BorelK
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Mt n → (H →L[ℂ] H)}
namespace GlobalTheory.HolDict.BorelK
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (σ : Mt n → (H →L[ℂ] H)), IsDS ε lam σ → ∀ v ∈ lowKSub ε lam σ, SmoothVec (lieH (Formalism.REAL.Jm ε)) σ v → IsWtOn (Formalism.REAL.Kset ε) σ (fun a => Formalism.QuantumDeterminants.lowK ε lam (revNeg ε a)) v → (∀ a, dRepC (Formalism.REAL.Jm ε) σ (Matrix.single a a 1) v = ((Formalism.QuantumDeterminants.lowK ε lam (revNeg ε a) : ℝ) : ℂ) • v) ∧ ∀ a c : Fin n, ε a = ε c → revNeg ε a < revNeg ε c → dRepC (Formalism.REAL.Jm ε) σ (Matrix.single a c 1) v = 0 := by
  intro n ε lam H _ _ σ hDS v hvL hs hv
  obtain ⟨hC, -, hσ, -⟩ := hDS
  haveI := hC
  refine ⟨fun a => dRepC_diag hσ hv a, ?_⟩
  intro a c hac hlt
  set s := revNeg ε with hs_def
  let P : Mt n := Matrix.of fun i j => if s j = i then (1 : ℂ) else 0
  let Q : Mt n := Matrix.of fun i j => if s i = j then (1 : ℂ) else 0
  have hPQ : Pᴴ = Q := by
    ext i j
    simp only [Matrix.conjTranspose_apply, P, Q, Matrix.of_apply]
    split_ifs <;> simp
  have E1 : ∀ (M : Mt n) (i j : Fin n), (P * M) i j = M (s.symm i) j := by
    intro M i j
    simp [Matrix.mul_apply, P, Equiv.apply_eq_iff_eq_symm_apply]
  have E2 : ∀ (M : Mt n) (i j : Fin n), (M * Q) i j = M i (s.symm j) := by
    intro M i j
    simp [Matrix.mul_apply, Q, Equiv.apply_eq_iff_eq_symm_apply]
  have E3 : ∀ (M : Mt n) (i j : Fin n), (M * P) i j = M i (s j) := by
    intro M i j
    simp [Matrix.mul_apply, P]
  have E4 : ∀ (M : Mt n) (i j : Fin n), (Q * M) i j = M (s i) j := by
    intro M i j
    simp [Matrix.mul_apply, Q]
  have hQP : Q * P = 1 := by
    ext i j
    rw [E4]
    simp only [P, Matrix.of_apply, Matrix.one_apply, s.injective.eq_iff]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  have hPQ1 : P * Q = 1 := by
    ext i j
    rw [E1]
    simp [Q, Matrix.one_apply]
  have hPK : P ∈ Formalism.REAL.Kset ε := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hPQ, hQP]
    · unfold Formalism.REAL.Jm
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [P, Matrix.of_apply]
      by_cases hij : s j = i
      · subst hij
        simp [hs_def, eps_revNeg]
      · simp [hij]
  have hPU : P ∈ UJset ε := mem_UJset_of_mem_Kset_divisor hPK
  have hPinv : P⁻¹ = Q := by rw [← hPQ]; exact Matrix.inv_eq_left_inv (by rw [hPQ, hQP])
  have hconjP : P * Matrix.single a c (1 : ℂ) * P⁻¹ = Matrix.single (s a) (s c) 1 := by
    rw [hPinv]
    ext i j
    rw [E2, E1]
    simp [Matrix.single, Equiv.eq_symm_apply]
  have hwtP : ∀ (ν : Fin n → ℝ) (x : H), IsWtOn (Formalism.REAL.Kset ε) σ ν x →
      IsWtOn (Formalism.REAL.Kset ε) σ (fun b => ν (s.symm b)) (σ P x) := by
    intro ν x hx θ hθ
    have hD' : Q * Matrix.diagonal (fun b => Complex.exp ((θ b : ℂ) * Complex.I)) * P =
        Matrix.diagonal (fun b => Complex.exp ((θ (s b) : ℂ) * Complex.I)) := by
      ext i j
      rw [E3, E4]
      simp [Matrix.diagonal_apply, s.injective.eq_iff]
    have hmulDP := hσ.1.2 _ (mem_UJset_of_mem_Kset_divisor hθ) P hPU
    have hmulP := hσ.1.2 P hPU (Q * Matrix.diagonal (fun b => Complex.exp ((θ b : ℂ) * Complex.I)) * P)
      (by rw [hD']; exact mem_UJset_of_mem_Kset_divisor (diagonal_exp_mem_Kset _))
    have hPD : P * (Q * Matrix.diagonal (fun b => Complex.exp ((θ b : ℂ) * Complex.I)) * P) =
        Matrix.diagonal (fun b => Complex.exp ((θ b : ℂ) * Complex.I)) * P := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ1, Matrix.one_mul]
    have hsumP : ∑ b, ν b * θ (s b) = ∑ b, ν (s.symm b) * θ b := by
      rw [← Equiv.sum_comp s (fun c => ν (s.symm c) * θ c)]
      simp only [Equiv.symm_apply_apply]
    calc σ (Matrix.diagonal fun b => Complex.exp ((θ b : ℂ) * Complex.I)) (σ P x)
        = σ (Matrix.diagonal (fun b => Complex.exp ((θ b : ℂ) * Complex.I)) * P) x := by
          rw [hmulDP]; rfl
      _ = σ P (σ (Q * Matrix.diagonal (fun b => Complex.exp ((θ b : ℂ) * Complex.I)) * P) x) := by
          rw [← hPD, hmulP]; rfl
      _ = Complex.exp (((∑ b, ν (s.symm b) * θ b : ℝ) : ℂ) * Complex.I) • σ P x := by
          rw [hD', hx (fun b => θ (s b)) (diagonal_exp_mem_Kset _), map_smul, hsumP]
  have h0 : SmoothVec (lieH (Formalism.REAL.Jm ε)) σ (0 : H) := fun k Xs _ => by
    simp only [map_zero]; exact contDiff_const
  obtain ⟨-, -, hequiv, -⟩ :=
    GlobalTheory.T.complexifiedDerivedAction_isLieAction n (Formalism.REAL.Jm ε) H σ (Formalism.REAL.Jm_conjTranspose ε) det_Jm hσ v 0 hs h0
  have hw2 := hwtP _ _ (isWtOn_root hσ hs hv a c)
  have hfun : (fun b => ((fun a => Formalism.QuantumDeterminants.lowK ε lam (s a)) + Formalism.REAL.root a c) (s.symm b)) =
      Formalism.QuantumDeterminants.lowK ε lam + Formalism.REAL.root (s a) (s c) := by
    funext b
    simp [Formalism.REAL.root, Pi.single_apply, Equiv.symm_apply_eq]
  rw [hfun] at hw2
  have horth := orth_of_not_cdom hσ hw2 (not_cdom (ε := ε) _ hlt)
  have hPv : σ P v ∈ lowKSub ε lam σ := stable_sSup P hPK v hvL
  have heq : σ P (dRepC (Formalism.REAL.Jm ε) σ (Matrix.single a c 1) v) =
      dRepC (Formalism.REAL.Jm ε) σ (Matrix.single (s a) (s c) 1) (σ P v) := by
    rw [hequiv P hPU, hconjP]
  rw [heq] at horth
  have hε' : ε (s a) = ε (s c) := by simp only [hs_def, eps_revNeg]; exact hac
  have hzero := inner_dRepC (stable_sSup (Λ := Formalism.QuantumDeterminants.lowK ε lam)) horth hPv hε'
  have hD0 := inner_self_eq_zero.mp hzero
  have hPw : σ P (dRepC (Formalism.REAL.Jm ε) σ (Matrix.single a c 1) v) = 0 := heq.trans hD0
  have hn := hσ.2.1 P hPU (dRepC (Formalism.REAL.Jm ε) σ (Matrix.single a c 1) v)
  rw [hPw, norm_zero] at hn
  exact norm_eq_zero.mp hn.symm
end GlobalTheory.HolDict.BorelK
