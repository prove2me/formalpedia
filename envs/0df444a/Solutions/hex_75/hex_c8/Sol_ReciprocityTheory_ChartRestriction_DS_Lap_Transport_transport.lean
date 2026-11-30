-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Transport.transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:51:16.86155+00:00
-- url     : https://prove2.me/submissions/1f66fe71-ade9-4e4a-a408-4a5bc5138d8a

import Definitions.hex_90.hex_c8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_EquivariantL2Space
import Definitions.hex_9a.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Unique
import Definitions.hex_39.hex_70.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ToMKMulInv
import Definitions.hex_2e.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportGeo
import Definitions.hex_b8.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JHaarSF
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_cd.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_Transport
import Theorems.hex_6e.hex_c8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Transport_uh_mul
import Theorems.hex_01.hex_eb.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Transport_uh_facts
import Theorems.hex_14.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Transport_conj_mem_uh
import Theorems.hex_92.hex_c3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Transport_aaFun_cayley
import Theorems.hex_aa.hex_e3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Transport_psiM_iso
import Theorems.hex_2b.hex_fe.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Transport_aaFun_data
import Theorems.hex_bc.hex_32.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Transport_aaFun_K
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
import Theorems.hex_57.hex_6c.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_S7_op_one__4c551cc26830
import Theorems.hex_2b.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_smul
import Theorems.hex_6c.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_uh_mul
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
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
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
open MeasureTheory Matrix
open scoped InnerProductSpace NNReal ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open Formalism.QuantumDeterminants
open ReciprocityTheory.ChartRestriction.DS.Lap.Transport
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Transport
theorem _root_.solution (hIC : IntCoefStatement) {k r : ℕ} (hk : 1 ≤ k) {ε : Fin (2 * r + k + 1) → Bool}
    {lam : Fin (2 * r + k + 1) → ℝ} {u : Fin k → ℝ} {h : ℝ} (hgap : GapLap ε lam h) :
    BesselNZ ε lam u → BesselAll ε lam u := by
  rintro ⟨T₀, μ₀, P₀, z₀, c₀, Vp₀, i₁, i₂, i₃, π₀, μW₀, μN₀, hμ₀, hP₀, hB₀, v₁, v₂, ξ₀, y₀, y, hy₀, hy, hne⟩
  intro T μ P z c Vp _ _ _ π μW μN hμ hP hB v hv
  have hμeq : μ = μ₀ := by
    funext a
    have h := (hμ a).trans (hμ₀ a).symm
    exact_mod_cast h
  subst hμeq

  obtain ⟨hb, hcay⟩ := aaFun_cayley T₀ μ hP₀ hP μW₀ μN₀ (Formalism.MainNotions.S.psiGen k r z₀ c₀) π₀ v₁ v₂ ξ₀
    (y₀ * (P₀⁻¹ * P)) (y * (P₀⁻¹ * P))
  have hbd := (uh_facts hP hb).1
  rw [Matrix.mul_nonsing_inv_cancel_right _ _ hbd, Matrix.mul_nonsing_inv_cancel_right _ _ hbd] at hcay
  rw [← hcay] at hne

  obtain ⟨a, U, κ, ha, hκ, hdata⟩ := aaFun_data hB₀ hB
  have had := (uh_facts hP ha).1
  have hne2 : aaFun T₀ μ P μW μN (Formalism.MainNotions.S.psiGen k r z c) π v₁ v₂ (U ξ₀)
      (a * (y₀ * (P₀⁻¹ * P))) (a * (y * (P₀⁻¹ * P))) ≠ 0 := by
    rw [hdata, Matrix.nonsing_inv_mul_cancel_left _ _ had, Matrix.nonsing_inv_mul_cancel_left _ _ had]
    exact smul_ne_zero (by exact_mod_cast hκ.ne') (fun h0 => hne (U.injective (by rw [h0, map_zero])))
  have hX₀ : a * (y₀ * (P₀⁻¹ * P)) ∈ UH (Hpk k r) := uh_mul ha (uh_mul hy₀ hb)
  have hX : a * (y * (P₀⁻¹ * P)) ∈ UH (Hpk k r) := uh_mul ha (uh_mul hy hb)

  obtain ⟨U₁, hU₁⟩ := psiM_iso T₀ T
  have hne3 : aaFun T μ P μW μN (Formalism.MainNotions.S.psiGen k r z c) π (U₁ v₁) (U₁ v₂) (U ξ₀)
      (a * (y₀ * (P₀⁻¹ * P))) (a * (y * (P₀⁻¹ * P))) ≠ 0 := by
    convert hne2 using 1
    unfold aaFun sInt psiCoef
    congr 1
    funext p
    simp only [hU₁, LinearIsometryEquiv.inner_map_map]

  set ψ := Formalism.MainNotions.S.psiGen k r z c with hψ
  let F : T.V → T.V → Vp → Mat k r → Mat k r → Mt k r × Mt k r → Vp := fun w₁ w₂ ξ Y₀ Y p =>
    psiCoef T μ P w₁ w₂ (Y₀⁻¹ * (Matrix.of p.1 * Matrix.of p.2 * Y)) •
      chiInv ψ π (Matrix.of p.1) (Matrix.of p.2) ξ
  have hA : ∀ w₁ w₂ ξ Y₀ Y, aaFun T μ P μW μN ψ π w₁ w₂ ξ Y₀ Y = ∫ p, F w₁ w₂ ξ Y₀ Y p ∂(μW.prod μN) :=
    fun _ _ _ _ _ => rfl
  have hint : ∀ w₁ w₂ ξ {Y₀ Y : Mat k r}, Y₀ ∈ UH (Hpk k r) → Y ∈ UH (Hpk k r) →
      Integrable (F w₁ w₂ ξ Y₀ Y) (μW.prod μN) :=
    fun w₁ w₂ ξ _ _ h₀ h₁ => hIC k r hk ε lam h hgap u Vp T μ hμ P hP z c π μW μN hB w₁ w₂ ξ _ _ h₀ h₁
  have hlin₁ : ∀ (b : ℂ) (w w' w₂ : T.V) ξ {Y₀ Y : Mat k r}, Y₀ ∈ UH (Hpk k r) → Y ∈ UH (Hpk k r) →
      aaFun T μ P μW μN ψ π (b • w + w') w₂ ξ Y₀ Y =
        b • aaFun T μ P μW μN ψ π w w₂ ξ Y₀ Y + aaFun T μ P μW μN ψ π w' w₂ ξ Y₀ Y := by
    intro b w w' w₂ ξ Y₀ Y h₀ h₁
    have e : F (b • w + w') w₂ ξ Y₀ Y = fun p => b • F w w₂ ξ Y₀ Y p + F w' w₂ ξ Y₀ Y p := by
      funext p
      simp only [F, psiCoef, map_add, map_smul, inner_add_right, inner_smul_right, add_smul, mul_smul]
    have i1 : Integrable (fun p => b • F w w₂ ξ Y₀ Y p) (μW.prod μN) := (hint w w₂ ξ h₀ h₁).smul b
    rw [hA, hA, hA, e, integral_add i1 (hint w' w₂ ξ h₀ h₁), integral_smul]
  have hlin₂ : ∀ (b : ℂ) (w₁ w w' : T.V) ξ {Y₀ Y : Mat k r}, Y₀ ∈ UH (Hpk k r) → Y ∈ UH (Hpk k r) →
      aaFun T μ P μW μN ψ π w₁ (b • w + w') ξ Y₀ Y =
        (starRingEnd ℂ b) • aaFun T μ P μW μN ψ π w₁ w ξ Y₀ Y + aaFun T μ P μW μN ψ π w₁ w' ξ Y₀ Y := by
    intro b w₁ w w' ξ Y₀ Y h₀ h₁
    have e : F w₁ (b • w + w') ξ Y₀ Y =
        fun p => (starRingEnd ℂ b) • F w₁ w ξ Y₀ Y p + F w₁ w' ξ Y₀ Y p := by
      funext p
      simp only [F, psiCoef, inner_add_left, inner_smul_left, add_smul, mul_smul]
    have i1 : Integrable (fun p => (starRingEnd ℂ b) • F w₁ w ξ Y₀ Y p) (μW.prod μN) :=
      (hint w₁ w ξ h₀ h₁).smul _
    rw [hA, hA, hA, e, integral_add i1 (hint w₁ w' ξ h₀ h₁), integral_smul]
  have hz₁ : ∀ w₂ ξ Y₀ Y, aaFun T μ P μW μN ψ π 0 w₂ ξ Y₀ Y = 0 := by
    intro w₂ ξ Y₀ Y
    simp [aaFun, sInt, psiCoef]
  have hz₂ : ∀ w₁ ξ Y₀ Y, aaFun T μ P μW μN ψ π w₁ 0 ξ Y₀ Y = 0 := by
    intro w₁ ξ Y₀ Y
    simp [aaFun, sInt, psiCoef]
  have hKmem : ∀ kk : S7.KG ε, P⁻¹ * S7.toMK kk * P ∈ UH (Hpk k r) :=
    fun kk => conj_mem_uh hP (by exact (kk : S7.UJ ε).2)
  have hop1 : ∀ w : T.V, T.op 1 w = w := fun w => by rw [S7.op_one']; rfl

  by_contra hcon'
  have hcon : ∀ (ξ : Vp) (x₀ x : Mat k r), x₀ ∈ UH (Hpk k r) → x ∈ UH (Hpk k r) →
      aaFun T μ P μW μN ψ π v v ξ x₀ x = 0 :=
    fun ξ x₀ x h0 h1 => by_contra fun h2 => hcon' ⟨ξ, x₀, x, h0, h1, h2⟩
  set ξ' := U ξ₀
  let Z₁ : Submodule ℂ T.V :=
    { carrier := {w | ∀ (k₂ : S7.KG ε) (Y₀ Y : Mat k r), Y₀ ∈ UH (Hpk k r) → Y ∈ UH (Hpk k r) →
          aaFun T μ P μW μN ψ π w (T.op k₂ v) ξ' Y₀ Y = 0}
      add_mem' := by
        intro w w' hw hw' k₂ Y₀ Y h₀ h₁
        have := hlin₁ 1 w w' (T.op k₂ v) ξ' h₀ h₁
        rw [one_smul, one_smul] at this
        rw [this, hw k₂ Y₀ Y h₀ h₁, hw' k₂ Y₀ Y h₀ h₁, add_zero]
      zero_mem' := fun k₂ Y₀ Y _ _ => hz₁ _ _ _ _
      smul_mem' := by
        intro b w hw k₂ Y₀ Y h₀ h₁
        have := hlin₁ b w 0 (T.op k₂ v) ξ' h₀ h₁
        rw [add_zero, hz₁, add_zero] at this
        rw [this, hw k₂ Y₀ Y h₀ h₁, smul_zero] }
  have hZ₁ : Z₁ = ⊤ := by
    rcases T.irred Z₁ (by
      intro kk w hw k₂ Y₀ Y h₀ h₁
      have := aaFun_K T μ hP hB kk 1 w (T.op k₂ v) ξ' h₀ h₁
      rw [hop1] at this
      rw [this]
      exact hw k₂ _ _ (uh_mul h₀ (hKmem 1)) (uh_mul h₁ (hKmem kk))) with h | h
    · exfalso
      have hvZ : v ∈ Z₁ := by
        intro k₂ Y₀ Y h₀ h₁
        have := aaFun_K T μ hP hB 1 k₂ v v ξ' h₀ h₁
        rw [hop1] at this
        rw [this]
        exact hcon ξ' _ _ (uh_mul h₀ (hKmem k₂)) (uh_mul h₁ (hKmem 1))
      rw [h, Submodule.mem_bot] at hvZ
      exact hv hvZ
    · exact h
  let Z₂ : Submodule ℂ T.V :=
    { carrier := {w | ∀ (w₁ : T.V) (Y₀ Y : Mat k r), Y₀ ∈ UH (Hpk k r) → Y ∈ UH (Hpk k r) →
          aaFun T μ P μW μN ψ π w₁ w ξ' Y₀ Y = 0}
      add_mem' := by
        intro w w' hw hw' w₁ Y₀ Y h₀ h₁
        have := hlin₂ 1 w₁ w w' ξ' h₀ h₁
        rw [one_smul, map_one, one_smul] at this
        rw [this, hw w₁ Y₀ Y h₀ h₁, hw' w₁ Y₀ Y h₀ h₁, add_zero]
      zero_mem' := fun w₁ Y₀ Y _ _ => hz₂ _ _ _ _
      smul_mem' := by
        intro b w hw w₁ Y₀ Y h₀ h₁
        have := hlin₂ b w₁ w 0 ξ' h₀ h₁
        rw [add_zero, hz₂, add_zero] at this
        rw [this, hw w₁ Y₀ Y h₀ h₁, smul_zero] }
  have hZ₂ : Z₂ = ⊤ := by
    rcases T.irred Z₂ (by
      intro kk w hw w₁ Y₀ Y h₀ h₁
      have := aaFun_K T μ hP hB 1 kk w₁ w ξ' h₀ h₁
      rw [hop1] at this
      rw [this]
      exact hw w₁ _ _ (uh_mul h₀ (hKmem kk)) (uh_mul h₁ (hKmem 1))) with h | h
    · exfalso
      have hvZ : v ∈ Z₂ := by
        intro w₁ Y₀ Y h₀ h₁
        have h1 : w₁ ∈ Z₁ := by rw [hZ₁]; exact Submodule.mem_top
        have := h1 1 Y₀ Y h₀ h₁
        rwa [hop1] at this
      rw [h, Submodule.mem_bot] at hvZ
      exact hv hvZ
    · exact h
  have hw₂ : U₁ v₂ ∈ Z₂ := by rw [hZ₂]; exact Submodule.mem_top
  exact hne3 (hw₂ (U₁ v₁) _ _ hX₀ hX)
end ReciprocityTheory.ChartRestriction.DS.Lap.Transport
