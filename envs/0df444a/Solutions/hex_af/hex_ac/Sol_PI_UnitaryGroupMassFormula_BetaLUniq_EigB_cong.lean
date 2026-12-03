-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaLUniq.EigB.cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:30:57.390153+00:00
-- url     : https://prove2.me/submissions/7686611f-4edd-4827-a801-eb2bdb4edff7

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_18.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_EqZeroOfNormLtOne
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
import Theorems.hex_56.hex_fe.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_le_locP
import Theorems.hex_b4.hex_d6.Thm_P2M_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_localization_le_localization_of_le_localization__94eae54c80ed
import Theorems.hex_b2.hex_3e.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_smulO
import Theorems.hex_54.hex_2e.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_XLam_le_loc
import Theorems.hex_88.hex_d0.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_e_mem_loc_adm
import Theorems.hex_1a.hex_a8.Thm_P2M_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_mem_g__12119bc18023
import Theorems.hex_8a.hex_8f.Thm_P2M_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_g_mem_g__97499d9cd407
import Theorems.hex_6d.hex_09.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_iotaLift
import Theorems.hex_81.hex_04.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_symm_mem
import Theorems.hex_5b.hex_20.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_symm_mem_X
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
open PI.UnitaryGroupMassFormula.BetaLUniq.EigA
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq PI.UnitaryGroupMassFormula.BetaLUniq.EigB
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {S : HSpace E}
variable (Λ : Submodule (𝓞 E) S.V)
variable {Λ}
namespace PI.UnitaryGroupMassFormula.BetaLUniq.EigB
theorem _root_.solution {g r : ℕ} {T T' : E} {F : LFlag S r T} {F' F'' : LFlag S r T'}
    {ξ' ξ'' : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E)} (β₁ β₂ : S.V ≃ₗ[E] S.V)
    (hU : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ) (hFC : IsFixedConv Λ g F) (hA' : AdmWit Λ g F F' ξ')
    (hA'' : AdmWit Λ g F F'' ξ'') (hP1 : IsPair Λ F F' F'' β₁ g) (hP2 : IsPair Λ F F' F'' β₂ g)
    (P : HeightOneSpectrum (𝓞 E)) (hgP : (g : 𝓞 E) ∈ P.asIdeal) (y : S.V) (hyΛ : y ∈ Λ)
    (hyo : y ∈ orth S (Xsp F')) :
    ∃ s : 𝓞 E, s ∉ P.asIdeal ∧
      s • (β₁.symm (β₂ y) - y) ∈ Ideal.span {(g : 𝓞 E)} • Λ ⊔ XLam Λ F' := by
  have hPp := P.isPrime
  obtain ⟨t, ht, l, hl, hlx⟩ := iotaLift hU hFC hA' P hgP y hyΛ hyo
  set x := t • y
  have hx : x ∈ Lrep Λ F' := ⟨Λ.smul_mem t hyΛ, Submodule.smul_of_tower_mem _ t hyo⟩
  have hN' : l - x ∈ NgX Λ g F F' := Submodule.mem_sup_left (Submodule.mem_sup_left hlx)
  have h1 := (hP1.2.2.2 x hx l hl).mp hN'
  have h2 := (hP2.2.2.2 x hx l hl).mp hN'
  have hd : β₂ x - β₁ x ∈ NgX Λ g F F'' := by
    have : β₂ x - β₁ x = (l - β₁ x) - (l - β₂ x) := by abel
    rw [this]; exact Submodule.sub_mem _ h1 h2
  have hle : NgX Λ g F F'' ≤ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal
      (Ideal.span {(g : 𝓞 E)} • Λ ⊔ XLam Λ F'') := by
    apply sup_le (sup_le ((le_sup_left).trans (le_locP _ _)) ?_) ((le_sup_right).trans (le_locP _ _))
    refine (XLam_le_loc hFC P hgP).trans (localization_le_localization_of_le_localization' _ ?_)
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact e_mem_loc_adm hFC hA'' P hgP a
  obtain ⟨s, hs, hsd⟩ := hle hd
  obtain ⟨z₁, hz₁, z₂, hz₂, hz⟩ := Submodule.mem_sup.mp hsd
  obtain ⟨l₁, hl₁, rfl⟩ := mem_gΛ (Λ := Λ) g hz₁
  refine ⟨s * t, fun h => ?_, ?_⟩
  · rcases hPp.mem_or_mem h with h | h
    · exact hs h
    · exact ht h
  · have key : (s * t) • (β₁.symm (β₂ y) - y) = β₁.symm (s • (β₂ x - β₁ x)) := by
      simp only [x, smulO, map_smul, map_sub, LinearEquiv.symm_apply_apply, smul_sub, map_mul,
        mul_smul]
    rw [key, ← hz, map_add, smulO, map_smul, ← smulO]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (g_mem_gΛ (Λ := Λ) g
      (symm_mem hP1.1 hl₁))) (Submodule.mem_sup_right ⟨symm_mem hP1.1 hz₂.1, ?_⟩)
    exact symm_mem_X hP1.2.1 hz₂.2
end PI.UnitaryGroupMassFormula.BetaLUniq.EigB
