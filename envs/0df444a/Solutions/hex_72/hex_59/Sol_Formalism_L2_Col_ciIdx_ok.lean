-- Prove2me | solution 1 for Formalism.L2.Col.ciIdx_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:06:53.090511+00:00
-- url     : https://prove2.me/submissions/f2228190-8b47-40d6-abb4-e59d51b9fba0

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_81.hex_0b.Thm_Formalism_L2_Col_ciCst_ok
import Theorems.hex_86.hex_24.Thm_Formalism_L2_Col_ciPrX_le
import Theorems.hex_01.hex_c7.Thm_Formalism_L2_Col_ciJat
import Theorems.hex_9e.hex_6b.Thm_Formalism_L2_Col_first_level_reduction_group
import Theorems.hex_4c.hex_8d.Thm_Formalism_L2_Col_second_level_reduction_group
import Theorems.hex_e6.hex_fe.Thm_Formalism_L2_Col_character_first_level_group
import Theorems.hex_93.hex_48.Thm_Formalism_L2_Col_character_second_level_group
import Theorems.hex_39.hex_f2.Thm_Formalism_L2_Col_ciNotQ
import Theorems.hex_85.hex_4e.Thm_Formalism_L2_Col_ciMemG
import Theorems.hex_8c.hex_60.Thm_Formalism_L2_Col_ciPsiSupp
import Theorems.hex_5b.hex_17.Thm_Formalism_L2_Col_ciPsiSuppX
import Theorems.hex_e0.hex_a9.Thm_Formalism_L2_Col_ciPsiInv
import Theorems.hex_46.hex_9b.Thm_Formalism_L2_Col_ciPsiInvX
import Theorems.hex_fb.hex_e1.Thm_Formalism_L2_Col_ciMuq_tie
import Theorems.hex_1c.hex_23.Thm_Formalism_L2_Col_ciCst_weil
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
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
variable {X : Fields} {Pr : Primes X} (Ch : Chars X Pr Examples₂.R0.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ)
  {mq : ℕ → rowSG Pr sel (mu0 X.F X.E X.K S) → X.K}
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hCh : Ch.Ok) (h4 : ∀ w ∈ Pr.vGs, qOf w % 4 = 1) (G : ChGlob X Examples₂.R0.m)
    (hW : Ch.WeilTied G.σ₀ G.xi0) (hxi : ∀ w ∈ Pr.vGs, IntAt w G.xi0 ∧ redP w G.xi0 ≠ 0)
    (hmu : ∀ (j : Fin Examples₂.R0.m) (w : {w // w ∈ Pr.vGs}) (x : X.Eˣ) (y : 𝓞 X.E) (c : (𝓞 X.E ⧸ w.1.asIdeal)ˣ), (x : X.E) = (y : X.E) →
      (c : 𝓞 X.E ⧸ w.1.asIdeal) = Ideal.Quotient.mk w.1.asIdeal y →
      (((G.mu0 j).locK w.1 x : ℂˣ) : ℂ) = G.σ₀ (((Ch.chi j w c)⁻¹ : X.Kˣ) : X.K))
    (hval : ∀ (j : Fin Examples₂.R0.m) (w : HeightOneSpectrum (𝓞 X.E)), w ∈ Pr.vGs →
      ∃ y : X.K, G.σ₀ y = ((((G.mu0 j).locK w (ciQU w)) : ℂˣ) : ℂ)⁻¹) :
    (ciIdx Ch (QE sel ((mu0 X.F X.E X.K S : Tup X.F X.E X.K S) : Chr X.F X.E X.K))).Ok Ch sel (mu0 X.F X.E X.K S)
      (ciCst Ch (rowSG Pr sel (mu0 X.F X.E X.K S)) (ciMuq G ((mu0 X.F X.E X.K S : Tup X.F X.E X.K S) : Chr X.F X.E X.K))) G 0 := by
  refine
    { hm := rfl
      cst_ok := ciCst_ok hPr hCh (fun P hP => ciMemG sel S ⟨P, hP⟩) (fun P hP => h4 P (ciMemG sel S ⟨P, hP⟩))
      xiUnitAtPrime := fun P => hxi P.1 (ciMemG sel S P)
      weil := ciCst_weil Ch hX hPr (fun P hP => ciMemG sel S ⟨P, hP⟩) _ hW (fun P hP => (hxi P (ciMemG sel S ⟨P, hP⟩)).1)
      muqQ := fun _ _ P hP => absurd (ciMemG sel S P) hP
      muqG := fun i h P hP qu hqu => ciMuq_tie G _ hval i h P hP qu hqu
      mu0G := hmu
      psi0 := ?_
      deep := fun _ _ _ _ i hi => absurd hi (Nat.not_lt_zero i)
      zero_uniq := ⟨⟨0, by decide⟩, fun b => Fin.ext (by have := b.2; simp at this; omega)⟩
      zero_h := fun _ _ => rfl
      zero_G := fun _ => rfl
      zero_Q := fun _ => rfl
      last_uniq := ⟨⟨0, by decide⟩, fun b => Fin.ext (by have := b.2; simp at this; omega)⟩
      last_h := fun _ _ => rfl
      nonvan := fun i hi => absurd hi (Nat.not_lt_zero i)
      inj := fun i hi => absurd hi (Nat.not_lt_zero i)
      surj := fun i hi => absurd hi (Nat.not_lt_zero i)
      stabG := fun _ _ _ _ => Subgroup.one_mem _
      depthG := fun _ _ => rfl
      depthQ := fun P hP => absurd (ciMemG sel S P) hP
      depthQ' := fun P hP => absurd (ciMemG sel S P) hP
      boundQ := fun _ _ P hP => absurd (ciMemG sel S P) hP
      psiSupp := ciPsiSupp Ch sel S hX hPr
      psiInv := ciPsiInv Ch sel S hX hPr
      xiSupp := fun i hi => absurd hi (Nat.not_lt_zero i)
      xiInv := fun i hi => absurd hi (Nat.not_lt_zero i)
      psiSuppX := ciPsiSuppX Ch sel S hX hPr
      psiInvX := ciPsiInvX Ch sel S hX hPr
      int := ?_
      grpQ := fun _ _ P => absurd P.2 (ciNotQ sel S P.1)
      chrQ := fun _ _ P => absurd P.2 (ciNotQ sel S P.1)
      grpG := ?_
      chrG := ?_ }
  · intro P a _ ha
    show ciPsi Ch P _ = _
    have hq0 : (qOf P.1 : X.E) ≠ 0 := by exact_mod_cast (ciQOf_prime hPr (ciMemG sel S P)).ne_zero
    unfold ciPsi
    rw [mul_div_cancel₀ _ hq0, if_pos ha]
  · intro j b P
    show Loc.prX (Loc.Cbe (Jat (Pr := Pr) (R := Examples₂.R0) false j P.1) 1) ≤ _
    rw [ciJat j (ciMemG sel S P)]
    exact ciPrX_le
  · intro j b w hbar
    have hj : j ≤ 1 := by
      by_contra h
      have h0 : (if j ≤ 1 then 1 else 0) = 0 := if_neg h
      exact Nat.not_lt_zero _ (lt_of_lt_of_eq (show Fin (if j ≤ 1 then 1 else 0) from b).2 h0)
    interval_cases j
    · exact first_level_reduction_group Ch hX hPr w hbar
    · exact second_level_reduction_group Ch hX hPr w hbar
  · intro j b w hbar g r hr hrg hred
    have hj : j ≤ 1 := by
      by_contra h
      have h0 : (if j ≤ 1 then 1 else 0) = 0 := if_neg h
      exact Nat.not_lt_zero _ (lt_of_lt_of_eq (show Fin (if j ≤ 1 then 1 else 0) from b).2 h0)
    interval_cases j
    · exact character_first_level_group Ch sel S hX hPr w _ hbar g r hr hrg hred
    · exact character_second_level_group Ch sel S hX hPr w _ hbar g r hr hrg hred
end Formalism.L2.Col
