-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaLUniq.EigB.iotaLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:28:14.179266+00:00
-- url     : https://prove2.me/submissions/53ce3772-9c74-4a3f-af04-157f7dfdca3a

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_18.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_EqZeroOfNormLtOne
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
import Theorems.hex_07.hex_ab.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_cO_coe
import Theorems.hex_8d.hex_45.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_mem_conjP
import Theorems.hex_aa.hex_4b.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_natCast_mem_conjP
import Theorems.hex_fe.hex_5d.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_localization_mono
import Theorems.hex_f3.hex_ad.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_exists_smul_mem_of_forall_mem_localization
import Theorems.hex_b2.hex_3e.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_smulO
import Theorems.hex_5b.hex_c6.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_hT_smul_left
import Theorems.hex_6b.hex_34.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_hT_smul_right
import Theorems.hex_e5.hex_e6.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_int_of_unimod
import Theorems.hex_90.hex_f8.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_Xsp_eq
import Theorems.hex_2f.hex_a9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_e_mem_loc
import Theorems.hex_88.hex_d0.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_e_mem_loc_adm
import Theorems.hex_df.hex_47.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_algebraMap_injO
import Theorems.hex_99.hex_94.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_noKill
import Theorems.hex_e5.hex_55.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_surj
import Theorems.hex_1a.hex_a8.Thm_P2M_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_mem_g__12119bc18023
import Theorems.hex_8a.hex_8f.Thm_P2M_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_g_mem_g__97499d9cd407
import Theorems.hex_cb.hex_de.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_hT_gl
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6a.hex_62.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_mem_orth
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
open PI.UnitaryGroupMassFormula.BetaLUniq.EigA
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq PI.UnitaryGroupMassFormula.BetaLUniq.EigB
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {S : HSpace E}
variable (Λ : Submodule (𝓞 E) S.V)
variable {Λ}
namespace PI.UnitaryGroupMassFormula.BetaLUniq.EigB
theorem _root_.solution {g r : ℕ} {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'}
    {ξ : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E)} (hU : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ)
    (hFC : IsFixedConv Λ g F) (hA : AdmWit Λ g F F' ξ) (P : HeightOneSpectrum (𝓞 E))
    (hgP : (g : 𝓞 E) ∈ P.asIdeal) (x' : S.V) (hx'Λ : x' ∈ Λ) (hx'o : x' ∈ orth S (Xsp F')) :
    ∃ t : 𝓞 E, t ∉ P.asIdeal ∧ ∃ l ∈ Lrep Λ F, l - t • x' ∈ Ideal.span {(g : 𝓞 E)} • Λ := by
  have hPp := P.isPrime
  set Q := conjPrime₂ P
  have hQp := Q.isPrime
  have hgQ := natCast_mem_conjP P g hgP
  obtain ⟨s₀, hs₀, hs₀e⟩ := exists_smul_mem_of_forall_mem_localization Q.asIdeal Λ F.fl.e
    (fun a => localization_mono _ inf_le_left (e_mem_loc hFC Q hgQ a))
  let ε : Fin r → S.V := fun a => s₀ • F.fl.e a
  obtain ⟨t₀, ht₀, hsurj⟩ := surj hU P ε hs₀e (noKill (Λ := Λ) hU hFC P hgP s₀ hs₀)
  obtain ⟨s₁', hs₁', hs₁e⟩ := exists_smul_mem_of_forall_mem_localization Q.asIdeal _ F.fl.e
    (fun a => e_mem_loc_adm (Λ := Λ) hFC hA Q hgQ a)
  have hval : ∀ a, ∃ o : 𝓞 E, algebraMap (𝓞 E) E (cO s₁') * S.hT (ε a) x' =
      (g : E) * algebraMap (𝓞 E) E o := by
    intro a
    obtain ⟨y₁, hy₁, y₂, hy₂, hsum⟩ := Submodule.mem_sup.mp (hs₁e a)
    obtain ⟨l₁, hl₁, rfl⟩ := mem_gΛ (Λ := Λ) g hy₁
    obtain ⟨o, ho⟩ := int_of_unimod Λ hU hl₁ hx'Λ
    refine ⟨cO s₀ * o, ?_⟩
    have h0 : S.hT y₂ x' = 0 := (mem_orth S).mp hx'o y₂ hy₂.2
    have h1 : S.hT (s₁' • F.fl.e a) x' = (g : E) * algebraMap (𝓞 E) E o := by
      rw [← hsum, map_add, LinearMap.add_apply, h0, add_zero, hT_gl, ho]
    rw [smulO, hT_smul_left, ← cO_coe] at h1
    simp only [ε]
    rw [smulO, hT_smul_left, ← cO_coe, map_mul]
    calc algebraMap (𝓞 E) E (cO s₁') * (algebraMap (𝓞 E) E (cO s₀) * S.hT (F.fl.e a) x')
        = algebraMap (𝓞 E) E (cO s₀) * (algebraMap (𝓞 E) E (cO s₁') * S.hT (F.fl.e a) x') := by ring
      _ = _ := by rw [h1]; ring
  choose u hu using hval
  obtain ⟨lam, hlam, hlamv⟩ := hsurj u
  let t : 𝓞 E := t₀ * cO s₁'
  let l : S.V := t • x' - (g : 𝓞 E) • lam
  have hs₁P : cO s₁' ∉ P.asIdeal := fun h => hs₁' ((mem_conjP P s₁').mpr h)
  refine ⟨t, fun h => ?_, l, ⟨?_, ?_⟩, ?_⟩
  · rcases hPp.mem_or_mem h with h | h
    · exact ht₀ h
    · exact hs₁P h
  · exact Λ.sub_mem (Λ.smul_mem _ hx'Λ) (Λ.smul_mem _ hlam)
  ·
    have hεl : ∀ a, S.hT (ε a) l = 0 := by
      intro a
      simp only [l, map_sub, smulO, hT_smul_right, hlamv]
      have := hu a
      simp only [t, map_mul]
      rw [mul_assoc, this, map_natCast]
      ring
    have hel : ∀ a, S.hT (F.fl.e a) l = 0 := by
      intro a
      have h := hεl a
      simp only [ε, smulO, hT_smul_left] at h
      rcases mul_eq_zero.mp h with h | h
      · exfalso
        have : algebraMap (𝓞 E) E s₀ = 0 := by
          have := congrArg star h; rwa [star_star, star_zero] at this
        apply hs₀
        rw [(algebraMap_injO (this.trans (map_zero _).symm))]
        exact zero_mem _
      · exact h
    show l ∈ orth S (Xsp F)
    rw [mem_orth]
    intro x hx
    rw [Xsp_eq] at hx
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨a, rfl⟩ := hy; exact hel a
    | zero => simp
    | add _ _ _ _ h1 h2 => simp [h1, h2]
    | smul c _ _ h => simp [h]
  · have : l - t • x' = -((g : 𝓞 E) • lam) := by simp only [l]; abel
    rw [this]
    exact Submodule.neg_mem _ (g_mem_gΛ (Λ := Λ) g hlam)
end PI.UnitaryGroupMassFormula.BetaLUniq.EigB
