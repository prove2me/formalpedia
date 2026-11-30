-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaLUniq.EigB.noKill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:22:51.262614+00:00
-- url     : https://prove2.me/submissions/3efd24af-f43c-4c9d-a3a2-b3f78362cab0

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_18.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_EqZeroOfNormLtOne
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
import Theorems.hex_07.hex_ab.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_cO_coe
import Theorems.hex_8d.hex_45.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_mem_conjP
import Theorems.hex_aa.hex_4b.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_natCast_mem_conjP
import Theorems.hex_b2.hex_3e.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_smulO
import Theorems.hex_5b.hex_c6.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_hT_smul_left
import Theorems.hex_86.hex_7b.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_mem_of_left_dual
import Theorems.hex_08.hex_e7.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_e_mem_Xsp
import Theorems.hex_54.hex_2e.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_XLam_le_loc
import Theorems.hex_20.hex_17.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_coe_smul
import Theorems.hex_90.hex_49.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_hT_sum_left
import Theorems.hex_df.hex_47.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_algebraMap_injO
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a2.hex_e4.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigA_exists_pi_b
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
theorem _root_.solution {g r : ℕ} {T : E} {F : LFlag S r T} (hU : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ)
    (hFC : IsFixedConv Λ g F) (P : HeightOneSpectrum (𝓞 E)) (hgP : (g : 𝓞 E) ∈ P.asIdeal)
    (s₀ : 𝓞 E) (hs₀ : s₀ ∉ (conjPrime₂ P).asIdeal) (c : Fin r → 𝓞 E)
    (hc : ∀ l ∈ Λ, ∃ p ∈ P.asIdeal, algebraMap (𝓞 E) E p =
      ∑ a, algebraMap (𝓞 E) E (c a) * S.hT (s₀ • F.fl.e a) l) :
    ∀ a, c a ∈ P.asIdeal := by
  have hPp := P.isPrime
  obtain ⟨π, hπP, hπ0, b, hbP, hbπ⟩ := exists_pi_b P.asIdeal P.ne_bot
  set πE := algebraMap (𝓞 E) E π with hπE_def
  have hπE : πE ≠ 0 := by
    intro h; apply hπ0; apply algebraMap_injO; rw [← hπE_def, h, map_zero]
  set bE := algebraMap (𝓞 E) E b
  set s₀E := algebraMap (𝓞 E) E s₀
  let y : S.V := ∑ a, star (algebraMap (𝓞 E) E (c a)) • (s₀ • F.fl.e a)
  let w : S.V := star (bE / πE) • y
  have hwl : ∀ l ∈ Λ, InO (S.hT w l) := by
    intro l hl
    obtain ⟨p, hp, hpe⟩ := hc l hl
    have e1 : S.hT w l = bE / πE * algebraMap (𝓞 E) E p := by
      simp only [w, y, hT_smul_left, star_star, hT_sum_left, hpe]
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (hbπ p hp)
    refine ⟨t, ?_⟩
    rw [e1]
    have : algebraMap (𝓞 E) E t * πE = bE * algebraMap (𝓞 E) E p := by
      rw [hπE_def, ← map_mul, ht, map_mul]
    field_simp
    rw [this]
  have hwΛ : w ∈ Λ := mem_of_left_dual Λ hU hwl
  have hwX : w ∈ Xsp F := by
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro a _
    apply Submodule.smul_mem
    exact Submodule.smul_of_tower_mem _ s₀ (e_mem_Xsp F a)
  have hQ := natCast_mem_conjP P g hgP
  obtain ⟨s', hs', hs'w⟩ := XLam_le_loc (Λ := Λ) hFC (conjPrime₂ P) hQ ⟨hwΛ, hwX⟩
  obtain ⟨o, ho⟩ := (Submodule.mem_span_range_iff_exists_fun (𝓞 E)).mp hs'w
  have hind := Fintype.linearIndependent_iff.mp F.fl.e_indep
    (fun a => algebraMap (𝓞 E) E (o a) -
      algebraMap (𝓞 E) E s' * (star (bE / πE) * (star (algebraMap (𝓞 E) E (c a)) * s₀E))) (by
      have h1 : ∑ a, algebraMap (𝓞 E) E (o a) • F.fl.e a = s' • w := by
        rw [← ho]; simp only [coe_smul]
      have h2 : s' • w = ∑ a, (algebraMap (𝓞 E) E s' * (star (bE / πE) *
          (star (algebraMap (𝓞 E) E (c a)) * s₀E))) • F.fl.e a := by
        simp only [w, y, smulO, Finset.smul_sum, smul_smul, s₀E]
      simp only [sub_smul, Finset.sum_sub_distrib, h1, h2, sub_self])
  intro a
  have ha := sub_eq_zero.mp (hind a)

  have hst := congrArg star ha
  rw [← cO_coe] at hst
  simp only [star_mul, star_star, star_div₀] at hst
  rw [← cO_coe, ← cO_coe] at hst

  have key : algebraMap (𝓞 E) E (cO (o a) * π) = algebraMap (𝓞 E) E (b * c a * cO s' * cO s₀) := by
    simp only [map_mul]
    rw [hst]
    field_simp
    ring
  have key' := algebraMap_injO key
  have hmem : b * c a * cO s' * cO s₀ ∈ P.asIdeal := by
    rw [← key']; exact Ideal.mul_mem_left _ _ hπP
  have hs'P : cO s' ∉ P.asIdeal := fun h => hs' ((mem_conjP P s').mpr h)
  have hs₀P : cO s₀ ∉ P.asIdeal := fun h => hs₀ ((mem_conjP P s₀).mpr h)
  rcases hPp.mem_or_mem hmem with h | h
  · rcases hPp.mem_or_mem h with h | h
    · rcases hPp.mem_or_mem h with h | h
      · exact absurd h hbP
      · exact h
    · exact absurd h hs'P
  · exact absurd h hs₀P
end PI.UnitaryGroupMassFormula.BetaLUniq.EigB
