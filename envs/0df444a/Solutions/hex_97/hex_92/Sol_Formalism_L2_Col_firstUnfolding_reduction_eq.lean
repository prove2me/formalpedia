-- Prove2me | solution 1 for Formalism.L2.Col.firstUnfolding_reduction_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:44:34.292489+00:00
-- url     : https://prove2.me/submissions/b6e5a160-86e7-47fc-afd9-525fce586be8

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Theorems.hex_8b.hex_55.Thm_Formalism_L2_Col_ocbS_card_vals
import Theorems.hex_ea.hex_73.Thm_Formalism_L2_Col_ocbS_sum_pi_fiber
import Theorems.hex_f8.hex_98.Thm_Formalism_L2_Col_coord_unipotentExtension_basisVec
import Theorems.hex_10.hex_9b.Thm_Formalism_L2_Col_ocbS_scE_free
import Theorems.hex_10.hex_02.Thm_Formalism_L2_Col_scaledEntry_unipotentExtension
import Theorems.hex_59.hex_42.Thm_Formalism_L2_Col_ocbS_chArg
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_08.hex_70.Thm_Formalism_L2_Col_ciIntAt_neg
import Theorems.hex_b0.hex_27.Thm_Formalism_L2_Col_ciIntAt_one
import Theorems.hex_24.hex_b8.Thm_Formalism_L2_Col_ciIntAt_sum
import Theorems.hex_61.hex_43.Thm_Formalism_L2_Col_ciIntAt_zero
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_51.hex_68.Thm_Formalism_L2_Col_redP_neg
import Theorems.hex_a1.hex_d5.Thm_Formalism_L2_Col_redP_one
import Theorems.hex_4d.hex_0b.Thm_Formalism_L2_Col_redP_sum
import Theorems.hex_a8.hex_b8.Thm_Formalism_L2_Col_redP_zero
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fe.hex_f2.Thm_Formalism_L2_Th1_A_CubeR_mem_range
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K L : Type} [Field E] [NumberField E] [Field K] [CharZero K] [Field L] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) (hp : q.Prime)
    (hcard : Nat.card (𝓞 E ⧸ P.asIdeal) = q) {n' c' n c : ℕ} (hc' : c' = c + 1) (σ : K →+* L)
    (Ψ : Loc.SF E K (n' + c') (n + c)) (Ψr : Loc.SF (𝓞 E ⧸ P.asIdeal) L (n' + (c + 1)) (n + c))
    (hsupp : ∀ y, Ψ y ≠ 0 → ∀ l s, l < n + c → s < n' + c' → IntAt P (ocbBEnt n' n q y l s))
    (hred : ∀ y ybar, (∀ l s, l < n + c → s < n' + c' → IntAt P (ocbBEnt n' n q y l s)) →
      (∀ l s, l < n + c → s < n' + c' → Loc.atN (ybar (Loc.eN _ _ s)) l = redP P (ocbBEnt n' n q y l s)) → σ (Ψ y) = Ψr ybar)
    (psi : E → K) (ψ₀ : 𝓞 E ⧸ P.asIdeal → L) (hpsi : ∀ a, IntAt P a → σ (psi (a / (q : E))) = ψ₀ (redP P a))
    {A B : ℕ} (hA : c + 1 ≤ A) (hB : 1 ≤ B) (xj : (Fin n' → E) →ₗ[E] (Fin n → E))
    (xbj : (Fin n' → 𝓞 E ⧸ P.asIdeal) →ₗ[𝓞 E ⧸ P.asIdeal] (Fin n → 𝓞 E ⧸ P.asIdeal)) (hx : ocbXInt P xj)
    (hxr : ocbXRed P xj xbj) :
    σ (Loc.E1 (n' := n') (c' := c') (n := n) (c := c) psi (LocE.valsQ E q A B) ((q : K) ^ B)⁻¹ Ψ xj) =
      (q : L) ^ ocbExp n' c n *
        Loc.E1 (k := 𝓞 E ⧸ P.asIdeal) (n' := n') (c' := c + 1) (n := n) (c := c) ψ₀ (@Finset.univ _ (resFintype P)) 1 Ψr xbj := by
  subst hc'
  classical
  letI : Fintype (𝓞 E ⧸ P.asIdeal) := resFintype P
  have hq0 : (q : E) ≠ 0 := ciQ_ne_zero hu
  have hqL : (q : L) ≠ 0 := by
    rw [← map_natCast σ]
    exact (map_ne_zero σ).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  let r : Loc.FC n' (c + 1) n c → E → Option (𝓞 E ⧸ P.asIdeal) := fun f v =>
    if IntAt P ((q : E) ^ ocbD n' n f.1.1.1 f.1.2.1 * v) then some (redP P ((q : E) ^ ocbD n' n f.1.1.1 f.1.2.1 * v)) else none
  let G : (Loc.FC n' (c + 1) n c → 𝓞 E ⧸ P.asIdeal) → L := fun ρ => Ψr (Loc.xx1 xbj ρ) * ψ₀ (-Loc.chArg (Loc.xx1 xbj ρ))
  let W : (Loc.FC n' (c + 1) n c → Option (𝓞 E ⧸ P.asIdeal)) → L := fun ω =>
    if h : ∀ f, (ω f).isSome then G (fun f => (ω f).get (h f)) else 0
  have hterm : ∀ t : Loc.FC n' (c + 1) n c → E,
      σ (Ψ (Loc.xx1 xj t) * psi (-Loc.chArg (Loc.xx1 xj t))) = W (fun f => r f (t f)) := by
    intro t
    by_cases hall : ∀ f : Loc.FC n' (c + 1) n c, IntAt P ((q : E) ^ ocbD n' n f.1.1.1 f.1.2.1 * t f)
    · obtain ⟨ρ, hρ⟩ : ∃ ρ : Loc.FC n' (c + 1) n c → 𝓞 E ⧸ P.asIdeal,
          ρ = fun f => redP P ((q : E) ^ ocbD n' n f.1.1.1 f.1.2.1 * t f) := ⟨_, rfl⟩
      have hr : (fun f => r f (t f)) = fun f => some (ρ f) := by
        funext f
        rw [hρ]
        exact if_pos (hall f)
      rw [hr]
      have hW : W (fun f => some (ρ f)) = G ρ := by
        simp only [W]
        exact dif_pos (fun _ => rfl)
      rw [hW]
      have hint : ∀ l s, l < n + c → s < n' + (c + 1) → IntAt P (ocbBEnt n' n q (Loc.xx1 xj t) l s) := by
        intro l s hl hs
        rw [scaledEntry_unipotentExtension xj t hl hs]
        by_cases hf : Loc.IsFree n' n c l s
        · rw [dif_pos hf, mul_comm]
          exact hall ⟨(⟨l, hl⟩, ⟨s, hs⟩), hf⟩
        · rw [dif_neg hf]
          by_cases hs' : s < n'
          · rw [if_pos hs']
            by_cases hln : l < n
            · rw [if_pos hln]
              exact hx l s hln hs'
            · rw [if_neg hln]
              exact ciIntAt_zero
          · rw [if_neg hs']
            by_cases he : l = n + (s - n')
            · rw [if_pos he]
              exact ciIntAt_one
            · rw [if_neg he]
              exact ciIntAt_zero
      have hrd : ∀ l s, l < n + c → s < n' + (c + 1) →
          Loc.atN (Loc.xx1 xbj ρ (Loc.eN _ _ s)) l = redP P (ocbBEnt n' n q (Loc.xx1 xj t) l s) := by
        intro l s hl hs
        rw [scaledEntry_unipotentExtension xj t hl hs, coord_unipotentExtension_basisVec xbj ρ hl hs]
        by_cases hf : Loc.IsFree n' n c l s
        · rw [dif_pos hf, dif_pos hf, hρ]
          exact congrArg (redP P) (mul_comm _ _)
        · rw [dif_neg hf, dif_neg hf]
          by_cases hs' : s < n'
          · rw [if_pos hs', if_pos hs']
            by_cases hln : l < n
            · rw [if_pos hln, if_pos hln]
              exact hxr l s hln hs'
            · rw [if_neg hln, if_neg hln]
              exact redP_zero.symm
          · rw [if_neg hs', if_neg hs']
            by_cases he : l = n + (s - n')
            · rw [if_pos he, if_pos he]
              exact redP_one.symm
            · rw [if_neg he, if_neg he]
              exact redP_zero.symm
      rw [map_mul, hred _ _ hint hrd]
      simp only [G]
      congr 1
      have hS : ∀ i ∈ Finset.range c, IntAt P (ocbBEnt n' n q (Loc.xx1 xj t) (n + i) (n' + i + 1)) :=
        fun i hi => hint _ _ (by rw [Finset.mem_range] at hi; omega) (by rw [Finset.mem_range] at hi; omega)
      rw [ocbS_chArg hq0, ← neg_div, hpsi _ (ciIntAt_neg (ciIntAt_sum _ _ hS)), redP_neg (ciIntAt_sum _ _ hS),
        redP_sum _ _ hS]
      unfold Loc.chArg
      congr 2
      refine Finset.sum_congr rfl fun i hi => (hrd _ _ ?_ ?_).symm
      · rw [Finset.mem_range] at hi
        omega
      · rw [Finset.mem_range] at hi
        omega
    · push Not at hall
      obtain ⟨f, hf⟩ := hall
      have hW : W (fun f => r f (t f)) = 0 := by
        simp only [W]
        rw [dif_neg]
        intro h
        have h1 := h f
        simp [r, hf] at h1
      rw [hW]
      have h0 : Ψ (Loc.xx1 xj t) = 0 := by
        by_contra hne
        have h1 := hsupp _ hne f.1.1.1 f.1.2.1 f.1.1.2 f.1.2.2
        rw [scaledEntry_unipotentExtension xj t f.1.1.2 f.1.2.2, dif_pos f.2, mul_comm] at h1
        exact hf h1
      rw [h0, zero_mul, map_zero]
  have hcardf : ∀ (f : Loc.FC n' (c + 1) n c) (ρ : 𝓞 E ⧸ P.asIdeal),
      ((((LocE.valsQ E q A B).filter (fun v => r f v = some ρ)).card : ℕ) : L) =
        (q : L) ^ (B + ocbD n' n f.1.1.1 f.1.2.1 - 1) := by
    intro f ρ
    have hd := ocbS_scE_free f.1.1.2 f.1.2.2 f.2
    have e : (LocE.valsQ E q A B).filter (fun v => r f v = some ρ) =
        (LocE.valsQ E q A B).filter (fun v => IntAt P ((q : E) ^ ocbD n' n f.1.1.1 f.1.2.1 * v) ∧
          redP P ((q : E) ^ ocbD n' n f.1.1.1 f.1.2.1 * v) = ρ) := by
      refine Finset.filter_congr fun v _ => ?_
      simp only [r]
      split_ifs with h
      · simp [h]
      · simp [h]
    rw [e, ocbS_card_vals hq hu hp hcard (le_trans hd.2.2 hA) hB ρ, Nat.cast_pow]
  have hsumω : ∑ ω : Loc.FC n' (c + 1) n c → Option (𝓞 E ⧸ P.asIdeal),
      W ω * ∏ f, ((((LocE.valsQ E q A B).filter (fun v => r f v = ω f)).card : ℕ) : L) =
      ∑ ρ : Loc.FC n' (c + 1) n c → 𝓞 E ⧸ P.asIdeal,
        G ρ * ∏ f : Loc.FC n' (c + 1) n c, (q : L) ^ (B + ocbD n' n f.1.1.1 f.1.2.1 - 1) := by
    rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image (fun ρ : Loc.FC n' (c + 1) n c → 𝓞 E ⧸ P.asIdeal => fun f => some (ρ f)))) ?_]
    · rw [Finset.sum_image (fun ρ₁ _ ρ₂ _ h => funext fun f => Option.some_injective _ (congrFun h f))]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      have hW : W (fun f => some (ρ f)) = G ρ := by
        simp only [W]
        exact dif_pos (fun _ => rfl)
      rw [hW]
      congr 1
      exact Finset.prod_congr rfl fun f _ => hcardf f (ρ f)
    · intro ω _ hω
      simp only [W]
      rw [dif_neg, zero_mul]
      intro h
      apply hω
      rw [Finset.mem_image]
      exact ⟨fun f => (ω f).get (h f), Finset.mem_univ _, funext fun f => Option.some_get (h f)⟩
  have hexp : ∑ f : Loc.FC n' (c + 1) n c, (B + ocbD n' n f.1.1.1 f.1.2.1 - 1) =
      B * Fintype.card (Loc.FC n' (c + 1) n c) + ocbExp n' c n := by
    unfold ocbExp
    rw [show B * Fintype.card (Loc.FC n' (c + 1) n c) = ∑ _f : Loc.FC n' (c + 1) n c, B by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm], ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    have := (ocbS_scE_free f.1.1.2 f.1.2.2 f.2).2.1
    omega
  unfold Loc.E1
  rw [map_mul, map_pow, map_sum, Finset.sum_congr rfl (fun t _ => hterm t),
    ocbS_sum_pi_fiber (fun _ => LocE.valsQ E q A B) r W]
  rw [hsumω, Fintype.piFinset_univ, one_pow, one_mul, ← Finset.sum_mul, Finset.prod_pow_eq_pow_sum, hexp, map_inv₀, map_pow,
    map_natCast, inv_pow, ← pow_mul, pow_add]
  have hne : (q : L) ^ (B * Fintype.card (Loc.FC n' (c + 1) n c)) ≠ 0 := pow_ne_zero _ hqL
  have hG : ∑ ρ : Loc.FC n' (c + 1) n c → 𝓞 E ⧸ P.asIdeal, G ρ =
      ∑ ρ : Loc.FC n' (c + 1) n c → 𝓞 E ⧸ P.asIdeal, Ψr (Loc.xx1 xbj ρ) * ψ₀ (-Loc.chArg (Loc.xx1 xbj ρ)) := rfl
  rw [hG]
  generalize (∑ ρ : Loc.FC n' (c + 1) n c → 𝓞 E ⧸ P.asIdeal, Ψr (Loc.xx1 xbj ρ) * ψ₀ (-Loc.chArg (Loc.xx1 xbj ρ))) = S
  generalize (q : L) ^ (B * Fintype.card (Loc.FC n' (c + 1) n c)) = Z at hne ⊢
  rw [mul_comm S, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
end Formalism.L2.Col
