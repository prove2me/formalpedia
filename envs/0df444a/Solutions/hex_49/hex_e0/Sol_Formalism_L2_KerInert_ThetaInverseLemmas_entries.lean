-- Prove2me | solution 1 for Formalism.L2.KerInert.ThetaInverseLemmas.entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:49:55.627533+00:00
-- url     : https://prove2.me/submissions/a97b2f78-0531-4e16-9374-98bf23b3476f

import Definitions.hex_4c.hex_6c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMInv
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_74.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpDict
import Definitions.hex_f5.hex_d1.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_UnitSubstOfLoc
import Theorems.hex_f3.hex_52.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_okp_range
import Theorems.hex_f1.hex_30.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_tauE_apply
import Theorems.hex_28.hex_c2.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_lift_mem
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_fe.hex_f2.Thm_Formalism_L2_Th1_A_CubeR_mem_range
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_4d.hex_06.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_hs1
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_38.hex_72.Thm_Formalism_MainNotions_Ext_CutA_norm_int_cp_eq_one
import Theorems.hex_78.hex_71.Thm_Formalism_MainNotions_Ext_CutA_okp_norm_le
import Theorems.hex_c1.hex_a3.Thm_Formalism_MainNotions_Ext_tauKp_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism.L2.KerInert.ThetaInverseLemmas
open Formalism.MainNotions.GL3Theta Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA IntegralOrthonormalChange
open scoped Matrix
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace Formalism.L2.KerInert.ThetaInverseLemmas
theorem _root_.solution {r : ℕ} (A A' : Matrix (Fin r) (Fin r) ℂ_[p])
    (Q : Fin r → Fin r → D.host.E) (hQK : ∀ i j, Q i j ∈ D.host.K)
    (hQp : ∀ i j, ∃ s : ℕ, Nat.Coprime s p ∧ ∃ c : 𝓞 D.host.K, (s : D.host.E) * Q i j = ((c : D.host.K) : D.host.E))
    (hA : ∀ i j, IsIntP (A i j) ∧
      A i j ∈ closure (Set.range fun x : D.host.K => lamC lam (D.host.φ₀ (x : D.host.E))))
    (hA' : ∀ i j, IsIntP (A' i j) ∧
      A' i j ∈ closure (Set.range fun x : D.host.K => lamC lam (D.host.φ₀ (x : D.host.E))))
    (hdet : ‖A.det‖ = 1) :
    ∀ i j, (A' * (Matrix.of fun m n => lamC lam (D.host.φ₀ (Q n m))) * A⁻¹) i j ∈
        closure (Set.range fun x : D.host.K => lamC lam (D.host.φ₀ (x : D.host.E))) ∧
      ‖(A' * (Matrix.of fun m n => lamC lam (D.host.φ₀ (Q n m))) * A⁻¹) i j‖ ≤ 1 := by
  have hp : p.Prime := Fact.out
  set S := Set.range fun x : D.host.K => lamC lam (D.host.φ₀ (x : D.host.E)) with hS
  let Kc : Subfield ℂ_[p] := (tauKp D lam).fieldRange.topologicalClosure
  have hKc : (Kc : Set ℂ_[p]) = closure S := by
    show closure ((tauKp D lam).fieldRange : Set ℂ_[p]) = closure S
    rw [RingHom.coe_fieldRange]
    congr 1
    ext x
    simp only [S, Set.mem_range, tauKp_apply]
  let R' : Subring ℂ_[p] := Kc.toSubring ⊓ intRing p
  have memR : ∀ x, x ∈ R' ↔ x ∈ closure S ∧ ‖x‖ ≤ 1 := fun x => by
    rw [← hKc]
    exact Iff.rfl
  have mulR : ∀ X Y : Matrix (Fin r) (Fin r) ℂ_[p], (∀ i j, X i j ∈ R') → (∀ i j, Y i j ∈ R') →
      ∀ i j, (X * Y) i j ∈ R' := fun X Y hX hY i j => by
    rw [Matrix.mul_apply]
    exact sum_mem fun k _ => mul_mem (hX i k) (hY k j)
  have hAR : ∀ i j, A i j ∈ R' := fun i j => (memR _).2 ⟨(hA i j).2, (hA i j).1⟩
  have hA'R : ∀ i j, A' i j ∈ R' := fun i j => (memR _).2 ⟨(hA' i j).2, (hA' i j).1⟩
  have hQR : ∀ m n, (Matrix.of fun m n => lamC lam (D.host.φ₀ (Q n m)) : Matrix (Fin r) (Fin r) ℂ_[p]) m n ∈ R' := by
    intro m n
    refine (memR _).2 ⟨subset_closure ⟨⟨Q n m, hQK n m⟩, rfl⟩, ?_⟩
    obtain ⟨s, hs, c, hc⟩ := hQp n m
    have h1 := congrArg (tauE D lam) hc
    rw [map_mul, map_natCast] at h1
    have hc1 : ‖tauE D lam ((c : D.host.K) : D.host.E)‖ ≤ 1 := by
      have := (okp_norm_le D lam _ (okp_range D lam c)).1
      rw [tauE_apply]
      exact this
    have hs1 : ‖(s : ℂ_[p])‖ = 1 := by
      have hnd : ¬ (p : ℤ) ∣ (s : ℤ) := by
        intro h
        have h' : p ∣ s := by exact_mod_cast h
        exact (hp.coprime_iff_not_dvd.1 hs.symm) h'
      simpa using norm_int_cp_eq_one (p := p) (s : ℤ) hnd
    show ‖lamC lam (D.host.φ₀ (Q n m))‖ ≤ 1
    rw [← tauE_apply]
    have h2 : ‖(s : ℂ_[p]) * tauE D lam (Q n m)‖ ≤ 1 := by rw [h1]; exact hc1
    rwa [norm_mul, hs1, one_mul] at h2
  obtain ⟨hdR, hadjR⟩ := lift_mem R' A hAR
  have hdinv : A.det⁻¹ ∈ R' := by
    refine (memR _).2 ⟨?_, ?_⟩
    · have hd : A.det ∈ (Kc : Set ℂ_[p]) := by rw [hKc]; exact ((memR _).1 hdR).1
      rw [← hKc]
      exact Kc.inv_mem hd
    · rw [norm_inv, hdet, inv_one]
  have hBR : ∀ i j, A⁻¹ i j ∈ R' := by
    intro i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact mul_mem hdinv (hadjR i j)
  intro i j
  exact (memR _).1 (mulR _ _ (mulR _ _ hA'R hQR) hBR i j)
end Formalism.L2.KerInert.ThetaInverseLemmas
