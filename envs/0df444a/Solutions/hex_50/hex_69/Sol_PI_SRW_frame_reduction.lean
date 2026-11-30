-- Prove2me | solution 1 for PI.SRW.frame_reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:38:18.394278+00:00
-- url     : https://prove2.me/submissions/a549d717-a393-467f-9685-c7aed88eca39

import Mathlib
import Definitions.hex_e0.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStepOf
import Definitions.hex_57.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_RetractionReduction
import Definitions.hex_1f.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_SesquilinearRepresentation
import Definitions.hex_5c.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_DualFamilyExists
import Definitions.hex_46.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_FrameReduction
import Theorems.hex_4c.hex_ce.Thm_PI_SRW_fi_zero
import Theorems.hex_cc.hex_e0.Thm_PI_SRW_fi_add
import Theorems.hex_19.hex_c1.Thm_PI_SRW_fi_smul
import Theorems.hex_29.hex_8e.Thm_PI_SRW_osmul
import Theorems.hex_54.hex_f5.Thm_PI_SRW_exists_not_int
import Theorems.hex_a9.hex_98.Thm_PI_SRW_mem_orth_iff
import Theorems.hex_10.hex_7a.Thm_PI_SRW_hX_left
import Theorems.hex_39.hex_2d.Thm_PI_SRW_X_le_orth
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8e.hex_f2.Thm_PI_SRW_dualFamilyExists
import Theorems.hex_3c.hex_d9.Thm_PI_SRW_retraction_reduction
import Theorems.hex_3c.hex_e2.Thm_PI_SRW_sesquilinearRepresentation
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.SRW
namespace PI.SRW
theorem _root_.solution : FrameStep := by
  intro E _ _ _ S r T aa F0 Λ hC
  obtain ⟨hlat, huni, hz, hprim, hX, haa, hcs, htr⟩ := hC
  have hXL : Λ ⊓ (F0.X).restrictScalars (𝓞 E) = Formalism.L2.SG.Saturated.latSpan aa F0.e := hX
  have hzo : ∀ y ∈ F0.X, S.hT y F0.z = 0 := hX_left F0 F0.z_orth
  have hXo : F0.X ≤ orth S F0.X := X_le_orth F0
  have hzorth : F0.z ∈ orth S F0.X := mem_orth_iff.2 hzo

  have hznX : F0.z ∉ F0.X := by
    intro hzX
    obtain ⟨c, hc⟩ := exists_not_int (E := E)
    have hcz : c • F0.z ∈ Lsub Λ (⟨F0, F0.z⟩ : LFlag S r T) := by
      refine Submodule.mem_inf.2 ⟨Submodule.mem_sup_right ?_, ?_⟩
      · exact (Submodule.restrictScalars_mem _ _ _).2 (F0.X.smul_mem c hzX)
      · exact (Submodule.restrictScalars_mem _ _ _).2 ((orth S F0.X).smul_mem c hzorth)
    obtain ⟨o, ho⟩ := hprim c hcz
    exact hc o ho

  let N : Submodule (𝓞 E) S.V := Formalism.L2.SG.Saturated.latSpan aa F0.e ⊔ Submodule.span (𝓞 E) {F0.z}
  have hlatΛ : Formalism.L2.SG.Saturated.latSpan aa F0.e ≤ Λ := hXL ▸ inf_le_left
  have hlatX : ∀ n ∈ Formalism.L2.SG.Saturated.latSpan aa F0.e, n ∈ F0.X := by
    intro n hn
    rw [← hXL] at hn
    exact (Submodule.restrictScalars_mem _ _ _).1 (Submodule.mem_inf.1 hn).2
  have hNΛ : N ≤ Λ := sup_le hlatΛ ((Submodule.span_singleton_le_iff_mem _ _).2 hz)
  have hzN : F0.z ∈ N := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hsat : ∀ (o : 𝓞 E) (x : S.V), o ≠ 0 → x ∈ Λ → o • x ∈ N → x ∈ N := by
    intro o x ho hx hox
    obtain ⟨n1, hn1, n2, hn2, hsum⟩ := Submodule.mem_sup.1 hox
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hn2
    have hoE : (o : E) ≠ 0 := (RingOfIntegers.coe_ne_zero_iff).2 ho
    have hn1X : n1 ∈ F0.X := hlatX n1 hn1
    have h1 : (o : E) • x = n1 + (t : E) • F0.z := by
      rw [← osmul, ← osmul, hsum]
    have hxeq : x = (o : E)⁻¹ • n1 + ((o : E)⁻¹ * (t : E)) • F0.z := by
      calc x = (o : E)⁻¹ • ((o : E) • x) := by rw [smul_smul, inv_mul_cancel₀ hoE, one_smul]
        _ = _ := by rw [h1, smul_add, smul_smul]
    have hxorth : x ∈ orth S F0.X := by
      rw [hxeq]
      exact add_mem ((orth S F0.X).smul_mem _ (hXo hn1X)) ((orth S F0.X).smul_mem _ hzorth)
    have hcz : ((o : E)⁻¹ * (t : E)) • F0.z ∈ Lsub Λ (⟨F0, F0.z⟩ : LFlag S r T) := by
      have he : ((o : E)⁻¹ * (t : E)) • F0.z = x + (-(o : E)⁻¹) • n1 := by
        rw [hxeq, neg_smul]; abel
      refine Submodule.mem_inf.2 ⟨?_, (Submodule.restrictScalars_mem _ _ _).2
        ((orth S F0.X).smul_mem _ hzorth)⟩
      rw [he]
      refine Submodule.add_mem_sup (Submodule.mem_inf.2 ⟨hx, ?_⟩) ?_
      · exact (Submodule.restrictScalars_mem _ _ _).2 hxorth
      · exact (Submodule.restrictScalars_mem _ _ _).2 (F0.X.smul_mem _ hn1X)
    obtain ⟨o', ho'⟩ := hprim _ hcz
    have hdiff : x - o' • F0.z ∈ Formalism.L2.SG.Saturated.latSpan aa F0.e := by
      rw [← hXL]
      refine Submodule.mem_inf.2 ⟨Λ.sub_mem hx (Λ.smul_mem o' hz), ?_⟩
      refine (Submodule.restrictScalars_mem _ _ _).2 ?_
      have he : x - o' • F0.z = (o : E)⁻¹ • n1 := by
        rw [osmul, ho', hxeq]; abel
      rw [he]
      exact F0.X.smul_mem _ hn1X
    have he : x = (x - o' • F0.z) + o' • F0.z := by abel
    rw [he]
    exact Submodule.add_mem_sup hdiff (Submodule.mem_span_singleton.2 ⟨o', rfl⟩)
  obtain ⟨ρ, hρN, hρid⟩ := retraction_reduction E S.V Λ N hNΛ hlat.fg hsat

  have hind : LinearIndependent E (Fin.snoc F0.e F0.z : Fin (r + 1) → S.V) :=
    F0.e_indep.finSnoc hznX
  obtain ⟨cf, hcf⟩ := dualFamilyExists E S.V (r + 1) _ hind
  have hcfe : ∀ b a, cf (Fin.castSucc b) (F0.e a) = if b = a then 1 else 0 := by
    intro b a
    have h := hcf (Fin.castSucc b) (Fin.castSucc a)
    simp only [Fin.snoc_castSucc, Fin.castSucc_inj] at h
    exact h
  have hcfz : ∀ b, cf (Fin.castSucc b) F0.z = 0 := by
    intro b
    have h := hcf (Fin.castSucc b) (Fin.last r)
    simp only [Fin.snoc_last, Fin.castSucc_ne_last, if_false] at h
    exact h
  have hcfN : ∀ b, ∀ n ∈ N, cf (Fin.castSucc b) n ∈ aa b := by
    intro b n hn
    obtain ⟨n1, hn1, n2, hn2, rfl⟩ := Submodule.mem_sup.1 hn
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hn2
    rw [map_add, osmul t, map_smul, hcfz, smul_zero, add_zero]
    clear hn
    induction hn1 using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, x, hx, rfl⟩ := hy
      rw [map_smul, hcfe, smul_eq_mul]
      split_ifs with hba
      · subst hba; rw [mul_one]; exact hx
      · rw [mul_zero]; exact fi_zero _
    | zero => rw [map_zero]; exact fi_zero _
    | add y y' _ _ h1 h2 => rw [map_add]; exact fi_add h1 h2
    | smul o y _ h1 =>
      rw [osmul o, map_smul, smul_eq_mul, ← Algebra.smul_def]
      exact fi_smul o h1

  have hw := fun b : Fin r =>
    sesquilinearRepresentation E S.V S.hT S.nondeg Λ hlat (((cf (Fin.castSucc b)).restrictScalars (𝓞 E)).comp ρ)
  choose f hf using hw
  have hfv : ∀ b, ∀ x (hx : x ∈ Λ), S.hT (f b) x = cf (Fin.castSucc b) (ρ ⟨x, hx⟩) :=
    fun b x hx => hf b ⟨x, hx⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro a b
    have hne : (aa a : Submodule (𝓞 E) E) ≠ ⊥ := FractionalIdeal.coeToSubmodule_ne_bot.2 (haa a)
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hxa : x • F0.e a ∈ Formalism.L2.SG.Saturated.latSpan aa F0.e :=
      Submodule.subset_span ⟨a, x, hx, rfl⟩
    have h1 := hfv b (x • F0.e a) (hlatΛ hxa)
    rw [hρid ⟨_, hlatΛ hxa⟩ (Submodule.mem_sup_left hxa)] at h1
    simp only [map_smul, hcfe, smul_eq_mul] at h1
    have h2 : S.hT (f b) (F0.e a) = if b = a then 1 else 0 := mul_left_cancel₀ hx0 h1
    have h3 := S.herm.eq (f b) (F0.e a)
    rw [h2] at h3
    rw [← h3]
    split_ifs with h4 h5 h5
    · simp
    · exact absurd h4.symm h5
    · exact absurd h5.symm h4
    · simp
  · intro b
    rw [hfv b F0.z hz, hρid ⟨F0.z, hz⟩ hzN]
    exact hcfz b
  · intro b x hx
    rw [hfv b x hx]
    exact hcfN b _ (hρN _)
end PI.SRW
