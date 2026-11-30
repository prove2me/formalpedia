-- Prove2me | solution 1 for GlobalTheory.Amp.ExtPow.bound_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:56:45.752134+00:00
-- url     : https://prove2.me/submissions/7a514912-d45f-477e-9baf-3463381f6850

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_57.hex_ac.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_MinkowskiNumberDvdFactorial
import Definitions.hex_77.hex_ab.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_UHMulInv
import Definitions.hex_83.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagGramNumberMulLeadingMinorLeTwoPow
import Theorems.hex_12.hex_de.Thm_GlobalTheory_Amp_ExtPow_gram_core
import Theorems.hex_8c.hex_8c.Thm_GlobalTheory_Amp_ExtPow_herm_conj
import Theorems.hex_d4.hex_7f.Thm_GlobalTheory_Amp_ExtPow_herm_cs
import Theorems.hex_d1.hex_c5.Thm_GlobalTheory_Amp_ExtPow_low_of_mem
import Theorems.hex_00.hex_08.Thm_GlobalTheory_Amp_ExtPow_low_eq
import Theorems.hex_2b.hex_90.Thm_GlobalTheory_Amp_ExtPow_herm_low
import Theorems.hex_1e.hex_fa.Thm_GlobalTheory_Amp_ExtPow_herm_low_low
import Theorems.hex_a2.hex_8c.Thm_GlobalTheory_Amp_ExtPow_herm_nonneg
import Theorems.hex_f4.hex_82.Thm_GlobalTheory_Amp_ExtPow_herm_sum_l
import Theorems.hex_36.hex_0d.Thm_GlobalTheory_Amp_ExtPow_Dj_eq
import Theorems.hex_6d.hex_20.Thm_GlobalTheory_Amp_ExtPow_unit_det
import Theorems.hex_a4.hex_bf.Thm_GlobalTheory_Amp_ExtPow_mul_GG
import Theorems.hex_6b.hex_1a.Thm_GlobalTheory_Amp_ExtPow_herm_adj
import Theorems.hex_5d.hex_c3.Thm_P2M_GlobalTheory_Amp_ExtPow_herm_adj__a493a25c8f30
import Theorems.hex_ed.hex_39.Thm_GlobalTheory_Amp_ExtPow_Zj_inv
import Theorems.hex_e7.hex_ad.Thm_GlobalTheory_Amp_ExtPow_mem_Ppos
import Theorems.hex_67.hex_bb.Thm_GlobalTheory_Amp_ExtPow_herm_pos_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3b.hex_06.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_Hpk_conjT
import Theorems.hex_d8.hex_09.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_Hpk_mulVec
import Theorems.hex_a8.hex_b7.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_UH
import Theorems.hex_5e.hex_cc.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_add_l
import Theorems.hex_db.hex_90.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_add_r
import Theorems.hex_be.hex_bc.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_smul_l
import Theorems.hex_8c.hex_76.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_smul_r
import Theorems.hex_16.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_sub_l
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_sub_r
import Theorems.hex_c0.hex_15.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_zero_l
import Theorems.hex_4a.hex_36.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_zero_r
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open ReciprocityTheory.ChartRestriction.DS.Xi.StepA (herm_add_l herm_add_r herm_sub_l herm_sub_r herm_smul_l herm_smul_r herm_zero_l herm_zero_r
  herm_UH Hpk_mulVec Hpk_conjT)
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.ExtPow
namespace GlobalTheory.Amp.ExtPow
theorem _root_.solution {k r j : ℕ} (hj : j ≤ r) {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hT : 0 < Tz k r z)
    {γ : Mat k r} (hγ : γ ∈ GG k r)
    (s₁ : ∀ v, Low r v → ∃ u, Low j u ∧ Low r (γ *ᵥ (v - u)))
    (s₂ : ∀ v, Low r v → ∃ u, Low j u ∧ Low r (γ⁻¹ *ᵥ (v - u)))
    {x : Mat k r} (hx : x ∈ GG k r) :
    Yj k r hj z z' γ x * Yj k r hj z' z γ⁻¹ (γ * x) * Dj k r hj z z' γ ≤ 2 ^ j := by
  have hγγ : γ⁻¹⁻¹ = γ := Matrix.nonsing_inv_nonsing_inv _ (unit_det hγ).1
  have hγx := mul_GG hγ hx
  unfold Yj
  rw [Dj_eq, Dj_eq, Zj_inv hj hγ, Matrix.det_conjTranspose, norm_star]
  set Z := Zj k r hj γ with hZ
  by_cases hd : Z.det = 0
  · rw [hd, norm_zero, mul_zero]; positivity
  have hd' : ‖Z.det‖ ≠ 0 := norm_ne_zero_iff.2 hd
  have hu : IsUnit Z.det := isUnit_iff_ne_zero.2 hd
  refine le_of_eq_of_le ?_ (gram_core (Ppos k r z z' γ x) (Ppos k r z' z γ⁻¹ (γ * x))
    (fun a : Fin j => x⁻¹ *ᵥ (γ⁻¹ *ᵥ bvec (eI k r (Fin.castLE hj a))))
    (fun a : Fin j => (γ * x)⁻¹ *ᵥ (γ⁻¹⁻¹ *ᵥ bvec (eI k r (Fin.castLE hj a)))) (Z⁻¹)ᵀ ?_)
  · rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_inv]
    field_simp
  intro p hp p' hp'
  obtain ⟨hHp, h₁, y₁, e₁, hy₁, a₀, -, a₁, b₁⟩ := mem_Ppos hp
  obtain ⟨hHp', h', y₂, e₂, hy₂, a₂, b₂, c₂, -⟩ := mem_Ppos hp'
  rw [hγγ] at c₂ ⊢
  simp only [herm_adj hγ] at a₁ b₁
  set h := γ *ᵥ h₁ with hh
  have ew : (γ * x) *ᵥ p.ofLp = h + γ *ᵥ y₁ := by rw [← Matrix.mulVec_mulVec, e₁, Matrix.mulVec_add]
  have hc : ∀ v, Low r v → herm (Hpk k r) h (γ *ᵥ v) = 0 := fun v hv => by
    rw [hh, herm_UH _ hγ]; exact herm_low a₀ hv
  have hc' : ∀ v, Low r v → herm (Hpk k r) h' (γ *ᵥ v) = 0 := fun v hv => by
    rw [← herm_adj' hγ]; exact herm_low (fun a => by rw [herm_adj' hγ]; exact c₂ a) hv
  have sw : ∀ u v, herm (Hpk k r) u v = 0 → herm (Hpk k r) v u = 0 := fun u v e => by
    rw [← herm_conj, e, star_zero]
  have n₁ : herm (Hpk k r) h h = ⟪p, p⟫_ℂ := by
    rw [← herm_pos_eq hHp, ← herm_UH _ hγx p.ofLp, ew, herm_add_l, herm_add_r, herm_add_r, hc _ hy₁, sw _ _ (hc _ hy₁),
      herm_UH _ hγ y₁, herm_low_low hy₁ hy₁]; ring
  have n₂ : herm (Hpk k r) h' h' = ⟪p', p'⟫_ℂ := by
    rw [← herm_pos_eq hHp', ← herm_UH _ hγx p'.ofLp, e₂, herm_add_l, herm_add_r, herm_add_r, herm_low a₂ hy₂,
      sw _ _ (herm_low a₂ hy₂), herm_low_low hy₂ hy₂]; ring
  have n₃ : herm (Hpk k r) (γ *ᵥ y₁) y₂ = ⟪p', p⟫_ℂ - herm (Hpk k r) h h' := by
    rw [← herm_pos_eq hHp, ← herm_UH _ hγx p.ofLp, ew, e₂, herm_add_l, herm_add_r, herm_add_r, herm_low a₁ hy₂,
      sw _ _ (hc' _ hy₁)]; ring
  let S : Submodule ℂ (Fin (2 * r + k + 1) → ℂ) :=
    { carrier := {v | (∀ a : Fin r, herm (Hpk k r) v (bvec (eI k r a)) = 0) ∧ herm (Hpk k r) v z = 0}
      zero_mem' := ⟨fun a => herm_zero_l _ _, herm_zero_l _ _⟩
      add_mem' := fun {u v} hu hv => ⟨fun a => by rw [herm_add_l, hu.1, hv.1, add_zero],
        by rw [herm_add_l, hu.2, hv.2, add_zero]⟩
      smul_mem' := fun c v hv => ⟨fun a => by rw [herm_smul_l, hv.1, mul_zero], by rw [herm_smul_l, hv.2, mul_zero]⟩ }
  have cs := herm_cs S (fun v hv => herm_nonneg hz hT hv.1 hv.2) h h' ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  have ip : ∀ q : EuclideanSpace ℂ (Fin (2 * r + k + 1)), (⟪q, q⟫_ℂ).re = ‖q‖ ^ 2 := fun q =>
    inner_self_eq_norm_sq (𝕜 := ℂ) q
  rw [n₁, n₂, ip, ip, ← mul_pow] at cs
  have cs' : ‖herm (Hpk k r) h h'‖ ≤ ‖p‖ * ‖p'‖ := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) cs
  have bd : ‖herm (Hpk k r) (γ *ᵥ y₁) y₂‖ ≤ 2 * ‖p‖ * ‖p'‖ := by
    rw [n₃]
    have := norm_inner_le_norm (𝕜 := ℂ) p' p
    have := norm_sub_le ⟪p', p⟫_ℂ (herm (Hpk k r) h h')
    linarith
  refine le_of_eq_of_le (congrArg _ ?_) bd
  obtain ⟨u₁, hu₁, hv₁⟩ := s₁ y₁ hy₁
  obtain ⟨u₂, hu₂, hv₂⟩ := s₂ y₂ hy₂
  have le : ∀ a : Fin r, Low r (bvec (eI k r a)) := fun a => low_of_mem (Submodule.subset_span ⟨a, rfl⟩)
  have lu₁ : Low r u₁ := fun i hi => hu₁ i (hj.trans hi)
  have lu₂ : Low r u₂ := fun i hi => hu₂ i (hj.trans hi)
  obtain ⟨α, hα⟩ : ∃ α : Fin j → ℂ, u₁ = ∑ a, α a • bvec (eI k r (Fin.castLE hj a)) := ⟨_, low_eq hj hu₁⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin j → ℂ, u₂ = ∑ a, β a • bvec (eI k r (Fin.castLE hj a)) := ⟨_, low_eq hj hu₂⟩
  have r₁ : ∀ v, Low r v → herm (Hpk k r) (γ *ᵥ y₁) v = herm (Hpk k r) (γ *ᵥ u₁) v := fun v hv => by
    have := herm_low_low hv₁ hv
    rwa [Matrix.mulVec_sub, herm_sub_l, sub_eq_zero] at this
  have r₂ : ∀ v, Low r v → herm (Hpk k r) y₂ (γ *ᵥ v) = herm (Hpk k r) u₂ (γ *ᵥ v) := fun v hv => by
    have := herm_low_low hv₂ hv
    rwa [herm_adj' hγ, herm_sub_l, sub_eq_zero] at this
  have g₁ : γ *ᵥ u₁ = ∑ a, α a • (γ *ᵥ bvec (eI k r (Fin.castLE hj a))) := by
    rw [hα, Matrix.mulVec_sum]; simp only [Matrix.mulVec_smul]
  have k₁ : ∀ a : Fin j, star (x⁻¹ *ᵥ (γ⁻¹ *ᵥ bvec (eI k r (Fin.castLE hj a)))) ⬝ᵥ p.ofLp = (Z *ᵥ α) a := fun a => by
    have : star (x⁻¹ *ᵥ (γ⁻¹ *ᵥ bvec (eI k r (Fin.castLE hj a)))) ⬝ᵥ p.ofLp =
        herm (Hpk k r) p.ofLp (x⁻¹ *ᵥ (γ⁻¹ *ᵥ bvec (eI k r (Fin.castLE hj a)))) := by rw [herm, hHp]
    rw [this, herm_adj hx, herm_adj hγ, Matrix.mulVec_mulVec, ew, herm_add_l, a₁, zero_add, r₁ _ (le _), g₁, herm_sum_l]
    simp only [Matrix.mulVec, dotProduct, mul_comm]
    rfl
  have k₂ : ∀ b : Fin j, star (star ((γ * x)⁻¹ *ᵥ (γ *ᵥ bvec (eI k r (Fin.castLE hj b)))) ⬝ᵥ p'.ofLp) =
      (star β ᵥ* Z) b := fun b => by
    have : star ((γ * x)⁻¹ *ᵥ (γ *ᵥ bvec (eI k r (Fin.castLE hj b)))) ⬝ᵥ p'.ofLp =
        herm (Hpk k r) p'.ofLp ((γ * x)⁻¹ *ᵥ (γ *ᵥ bvec (eI k r (Fin.castLE hj b)))) := by rw [herm, hHp']
    rw [this, herm_adj hγx, e₂, herm_add_l, c₂, zero_add, r₂ _ (le _), hβ, herm_sum_l, star_sum]
    simp only [star_mul', herm_conj]
    rfl
  have k₃ : herm (Hpk k r) (γ *ᵥ y₁) y₂ = star β ⬝ᵥ (Z *ᵥ α) := by
    rw [r₁ _ hy₂, ← herm_conj, r₂ _ lu₁, hβ, herm_sum_l, star_sum]
    simp only [star_mul', herm_conj]
    simp only [g₁, herm_sum_l]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  simp only [k₁, k₂]
  rw [k₃]
  have : star β ⬝ᵥ (Z *ᵥ α) = (star β ᵥ* Z) ⬝ᵥ (Z⁻¹ *ᵥ (Z *ᵥ α)) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec, Matrix.dotProduct_mulVec]
  rw [this]
  generalize star β ᵥ* Z = s
  generalize Z *ᵥ α = t
  rw [Finset.sum_comm]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
end GlobalTheory.Amp.ExtPow
