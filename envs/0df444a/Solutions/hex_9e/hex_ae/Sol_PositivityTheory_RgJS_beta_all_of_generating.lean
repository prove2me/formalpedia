-- Prove2me | solution 1 for PositivityTheory.RgJS.beta_all_of_generating
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:51:09.750731+00:00
-- url     : https://prove2.me/submissions/038aeb9e-b46a-47d5-a418-4c0d2b4acb5a

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_f9.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_ContinuityOfH_BetaAllOfGenerating
import Theorems.hex_49.hex_e3.Thm_PositivityTheory_RgJS_BetaAllContinuity_continuous_jt
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_b2.hex_6e.Thm_GroundTheory_Automorphic_Spherical_Bdd_mono
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open Finset Filter Topology GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
open PositivityTheory PositivityTheory.RgJS
open BetaAllContinuity
namespace PositivityTheory.RgJS
theorem _root_.solution : BetaGen → SumBd → SchurJT → BetaAll := by
  intro hG hS hJ m m' α β X A B hA hB hα hβ hX
  unfold BetaGen at hG
  unfold SumBd at hS
  unfold SchurJT at hJ
  simp only [hJ] at hG ⊢
  obtain ⟨B', hBB', hX'⟩ : ∃ B', B < B' ∧ ‖X‖ * A * B' < 1 := by
    have hc : Filter.Tendsto (fun t : ℝ => ‖X‖ * A * t) (𝓝 B) (𝓝 (‖X‖ * A * B)) :=
      tendsto_const_nhds.mul tendsto_id
    have hev : ∀ᶠ t in 𝓝[>] B, ‖X‖ * A * t < 1 :=
      (hc.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hX)
    obtain ⟨t, ht1, ht2⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨t, ht2, ht1⟩
  have hB' : 0 < B' := hB.trans hBB'
  let γ : ℝ → Fin m' → ℂˣ := fun t j =>
    β j * Units.mk0 ((Real.exp (t * ((j : ℕ) : ℝ)) : ℝ) : ℂ) (by exact_mod_cast (Real.exp_pos _).ne')
  let c : ℝ → Fin m' → ℂ := fun t j => ((γ t j : ℂˣ) : ℂ)
  have hγt : ∀ j, Filter.Tendsto (fun t => c t j) (𝓝[>] (0 : ℝ)) (𝓝 (β j : ℂ)) := by
    intro j
    have hcont : Continuous fun t : ℝ => c t j := by
      simp only [c, γ, Units.val_mul, Units.val_mk0]
      fun_prop
    have h0 : c 0 j = β j := by simp [c, γ]
    have := hcont.tendsto 0
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hγB : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, ‖c t j‖ ≤ B' := by
    rw [Filter.eventually_all]
    intro j
    have h2 : ‖(β j : ℂ)‖ < B' := (hβ j).trans_lt hBB'
    exact ((hγt j).norm.eventually (gt_mem_nhds h2)).mono fun t ht => ht.le
  have hdist : ∀ᶠ t in 𝓝[>] (0 : ℝ), Pairwise fun j j' => c t j ≠ c t j' := by
    have key : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j j', j ≠ j' → c t j ≠ c t j' := by
      rw [Filter.eventually_all]
      intro j
      rw [Filter.eventually_all]
      intro j'
      by_cases hjj : j = j'
      · exact Filter.Eventually.of_forall fun t h => absurd hjj h
      by_cases hb : (β j : ℂ) = β j'
      · filter_upwards [self_mem_nhdsWithin] with t ht _
        simp only [c, γ, Units.val_mul, Units.val_mk0]
        intro heq
        rw [hb] at heq
        have h3 := mul_left_cancel₀ (β j').ne_zero heq
        have h4 : Real.exp (t * ((j : ℕ) : ℝ)) = Real.exp (t * ((j' : ℕ) : ℝ)) := by exact_mod_cast h3
        have h5 := Real.exp_injective h4
        have ht' : (0 : ℝ) < t := ht
        have h6 : ((j : ℕ) : ℝ) = ((j' : ℕ) : ℝ) := mul_left_cancel₀ ht'.ne' h5
        exact hjj (Fin.ext (by exact_mod_cast h6))
      · have h1 : Filter.Tendsto (fun t => c t j - c t j') (𝓝[>] (0 : ℝ)) (𝓝 ((β j : ℂ) - β j')) :=
          (hγt j).sub (hγt j')
        have h2 : (β j : ℂ) - β j' ≠ 0 := sub_ne_zero.mpr hb
        exact (h1.eventually (eventually_ne_nhds h2)).mono fun t ht _ => sub_ne_zero.mp ht
    exact key.mono fun t ht j j' h => ht j j' h
  let G : (Fin m' → ℂ) → {l : Fin m' → ℕ // Antitone l} → ℂ := fun b l =>
    jt α (l : Fin m' → ℕ) * jt b (l : Fin m' → ℕ) * X ^ ∑ j : Fin m', (l : Fin m' → ℕ) j
  have hSa := hS m m' A B' ‖X‖ hA hB' (norm_nonneg _) hX'
  have hSb := hS m' m' B' B' 0 hB' hB' le_rfl (by simp)
  have hbound : ∀ b : Fin m' → ℂ, (∀ j, ‖b j‖ ≤ B') → ∀ l : {l : Fin m' → ℕ // Antitone l},
      ‖G b l‖ ≤ cjt m A (l : Fin m' → ℕ) * cjt m' B' (l : Fin m' → ℕ) * ‖X‖ ^ ∑ j : Fin m', (l : Fin m' → ℕ) j := by
    intro b hb l
    simp only [G, norm_mul, norm_pow]
    have h1 := hSa.2 α hα (l : Fin m' → ℕ)
    have h2 := hSb.2 b hb (l : Fin m' → ℕ)
    have h0 : 0 ≤ cjt m A (l : Fin m' → ℕ) := (norm_nonneg _).trans h1
    exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (norm_nonneg _) h0) (pow_nonneg (norm_nonneg _) _)
  have hsumG : Summable (G fun j => (β j : ℂ)) :=
    Summable.of_norm_bounded hSa.1 (hbound _ fun j => (hβ j).trans hBB'.le)
  have hc : Filter.Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 fun j => (β j : ℂ)) := tendsto_pi_nhds.mpr hγt
  have hpt : ∀ l, Filter.Tendsto (fun t => G (c t) l) (𝓝[>] (0 : ℝ)) (𝓝 (G (fun j => (β j : ℂ)) l)) := by
    intro l
    have h := ((continuous_jt (m := m') (l : Fin m' → ℕ)).tendsto _).comp hc
    exact (tendsto_const_nhds.mul h).mul tendsto_const_nhds
  have htsum : Filter.Tendsto (fun t => ∑' l, G (c t) l) (𝓝[>] (0 : ℝ)) (𝓝 (∑' l, G (fun j => (β j : ℂ)) l)) :=
    tendsto_tsum_of_dominated_convergence hSa.1 hpt (hγB.mono fun t ht l => hbound _ ht l)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∏ i : Fin m, ∏ j : Fin m', (1 - α i * c t j * X)⁻¹ = ∑' l, G (c t) l := by
    filter_upwards [hγB, hdist] with t hb hd
    exact (hG m m' α (γ t) X A B' hA hB' hα hb hX' hd).tsum_eq.symm
  have hP : Filter.Tendsto (fun t => ∏ i : Fin m, ∏ j : Fin m', (1 - α i * c t j * X)⁻¹) (𝓝[>] (0 : ℝ))
      (𝓝 (∏ i : Fin m, ∏ j : Fin m', (1 - α i * (β j : ℂ) * X)⁻¹)) := by
    refine tendsto_finset_prod _ fun i _ => tendsto_finset_prod _ fun j _ => ?_
    refine (tendsto_const_nhds.sub ((tendsto_const_nhds.mul (hγt j)).mul tendsto_const_nhds)).inv₀ ?_
    intro h0
    have h1 : α i * (β j : ℂ) * X = 1 := by linear_combination -h0
    have h2 : ‖α i * (β j : ℂ) * X‖ < 1 := by
      rw [norm_mul, norm_mul]
      calc ‖α i‖ * ‖(β j : ℂ)‖ * ‖X‖ ≤ A * B * ‖X‖ := by
            gcongr
            · exact hα i
            · exact hβ j
        _ = ‖X‖ * A * B := by ring
        _ < 1 := hX
    rw [h1, norm_one] at h2
    exact lt_irrefl _ h2
  have heq : ∑' l, G (fun j => (β j : ℂ)) l = ∏ i : Fin m, ∏ j : Fin m', (1 - α i * (β j : ℂ) * X)⁻¹ :=
    tendsto_nhds_unique htsum (hP.congr' hev)
  show HasSum (G fun j => (β j : ℂ)) _
  rw [← heq]
  exact hsumG.hasSum
end PositivityTheory.RgJS
