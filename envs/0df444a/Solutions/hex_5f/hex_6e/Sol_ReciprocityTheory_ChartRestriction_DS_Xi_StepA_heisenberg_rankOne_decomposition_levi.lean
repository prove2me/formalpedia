-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Xi.StepA.heisenberg_rankOne_decomposition_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:28:18.930639+00:00
-- url     : https://prove2.me/submissions/8f74bd2e-5e5b-46dd-b69a-a31a8ad9c2f7

import Definitions.hex_a6.hex_ef.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_LastBasisZero
import Definitions.hex_a7.hex_4b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_StarLastDotLast
import Theorems.hex_63.hex_70.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_ea_ga_sc
import Theorems.hex_a1.hex_38.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_ea_yx_ga
import Theorems.hex_79.hex_0b.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_phiV__sc_43d389974a74
import Theorems.hex_5f.hex_72.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_phiV__zero_a62222aba2e8
import Theorems.hex_49.hex_ff.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_UH_inv_mul
import Theorems.hex_6f.hex_ba.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_UH_mul_inv
import Theorems.hex_d5.hex_39.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_ea_gv_mul
import Theorems.hex_11.hex_7c.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_ea_heis0_zero
import Theorems.hex_06.hex_e1.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_ea_heis_lift
import Theorems.hex_0a.hex_f1.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_ea_hinv_gv
import Theorems.hex_84.hex_77.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_ea_inv_one
import Theorems.hex_ea.hex_35.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_ea_k_iff
import Theorems.hex_04.hex_bc.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_ea_k_inv_mem
import Theorems.hex_a8.hex_f2.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_ea_k_mul
import Theorems.hex_ee.hex_cc.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_ea_yx
import Theorems.hex_8a.hex_a8.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_ea_yx_iso
import Theorems.hex_55.hex_f7.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_ea_yx_li
import Theorems.hex_5b.hex_83.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_first_basis_middle_zero
import Theorems.hex_ff.hex_00.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_first_basis_zero
import Theorems.hex_37.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_heisenberg_first_basis
import Theorems.hex_0e.hex_21.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_heisenberg_last_basis
import Theorems.hex_c1.hex_89.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_last_first_eq_one
import Theorems.hex_be.hex_bc.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_smul_l
import Theorems.hex_5d.hex_07.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_last_basis_middle_zero
import Theorems.hex_4b.hex_0e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_last_basis_zero
import Theorems.hex_e8.hex_a2.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lev_lift
import Theorems.hex_0d.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_levi_fixes_base_vector
import Theorems.hex_ed.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_last
import Theorems.hex_54.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_mp
import Theorems.hex_eb.hex_9e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_zero_pos
import Theorems.hex_08.hex_67.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_long_weyl_sends_base_to_dual
import Theorems.hex_49.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_rankOneMatrix_last_basis
import Theorems.hex_a8.hex_9d.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_rankOneMatrix_lift
import Theorems.hex_74.hex_62.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_rankOne_mem_maximalCompact
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_rankOne_mem_unitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_last
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_mp
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_zero_pos



set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal NNReal ComplexConjugate ComplexOrder
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi ReciprocityTheory.ChartRestriction.DS.Xi.StepA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
namespace ReciprocityTheory.ChartRestriction.DS.Xi.StepA
theorem _root_.solution (hB2 : InductiveHeisenbergInputs) (hIW : IW) (k r' : ℕ) (hk : 1 ≤ k) (x : HPar k r') (c : ℂ) (hc : c ≠ 0) :
    ∃ κ ∈ Kset k (1 + r'), ∃ m ∈ GV k r', ∃ z : HPar k r',
      (heis0 k r' x)⁻¹ * w0 k r' c =
        κ * w0 k r' (c * (Real.sqrt (Ga k (1 + r') 0 (Yx k r' x)) : ℂ)) * ιLev k 1 r' m * heis0 k r' z ∧
      ∀ l : Fin (r' + 1), Ga k r' l (fun a => m *ᵥ phiV' k r' a) * Ga k (1 + r') 0 (Yx k r' x) =
        Ga k (1 + r') (sc r' l) (Yx k r' x) := by
  obtain ⟨_, hOSC, hOSM, _, _, _, _, hHI, _, hHM, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hHA⟩ := hB2
  have hG0 : 0 < Ga k (1 + r') 0 (Yx k r' x) := (ea_yx_ga hHM x).1
  have hD2 : Real.sqrt (Ga k (1 + r') 0 (Yx k r' x)) ^ 2 = Ga k (1 + r') 0 (Yx k r' x) := Real.sq_sqrt hG0.le
  set D := Real.sqrt (Ga k (1 + r') 0 (Yx k r' x)) with hDdef
  have hDpos : 0 < D := Real.sqrt_pos.mpr hG0
  have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hDpos.ne'
  have hsD : star (D : ℂ) = D := Complex.conj_ofReal D
  have hh := ea_hinv_gv hHI hHM x
  have hwc : w0 k r' c ∈ GV k (1 + r') := rankOne_mem_unitary hOSM hc
  obtain ⟨κ1, hκ1, τ, hτ, hYτ, hτn⟩ :=
    hIW k (1 + r') (Yx k r' x) hk (ea_yx_li hk hHI hHM hOSM x) (ea_yx_iso hk hHI hHM hOSM x)

  have hY0τ : Yx k r' x 0 = τ 0 0 • (κ1 *ᵥ e0 k r') := by
    rw [hYτ 0, Finset.sum_eq_single 0, phiV'_zero]
    · intro b _ hb
      rw [hτ (show id 0 < id b from Fin.pos_of_ne_zero hb), zero_smul]
    · simp
  have hτ0 : ‖τ 0 0‖ = D := by
    have h1 := hτn 0
    have hI : Finset.Iic (0 : Fin (1 + r' + 1)) = {0} := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_zero_iff]
    rw [hI, Finset.prod_singleton] at h1
    rw [hDdef, ← h1, Real.sqrt_sq (norm_nonneg _)]

  set u : ℂ := (D : ℂ) / star (τ 0 0) with hudef
  have hsu : (star u)⁻¹ = τ 0 0 / D := by
    rw [hudef, star_div₀, star_star, hsD, inv_div]
  have hu : ‖u‖ = 1 := by
    rw [hudef, norm_div, norm_star, Complex.norm_of_nonneg hDpos.le, hτ0, div_self hDpos.ne']
  set κ := κ1 * w0 k r' u with hκdef
  have hκ : κ ∈ Kset k (1 + r') := ea_k_mul hκ1 (rankOne_mem_maximalCompact hOSM hu)
  have hκK := ea_k_iff.mp hκ
  have hY0 : Yx k r' x 0 = κ *ᵥ ((D : ℂ) • es0 k r') := by
    rw [hκdef, mulVec_smul, ← mulVec_mulVec, rankOneMatrix_last_basis, hsu, mulVec_smul, smul_smul, hY0τ]
    congr 1
    field_simp
  have hY0' : Yx k r' x 0 = (heis0 k r' x)⁻¹ *ᵥ es0 k r' := by
    rw [ea_yx, phiV'_zero, ← mulVec_mulVec, long_weyl_sends_base_to_dual, one_smul]

  have hκinv : κ⁻¹ ∈ GV k (1 + r') := ea_k_inv_mem hκ
  have hκκ : ∀ v, κ⁻¹ *ᵥ (κ *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, UH_inv_mul k (1 + r') hκK.1, one_mulVec]
  set g := κ⁻¹ * (heis0 k r' x)⁻¹ * w0 k r' c with hgdef
  have hg : g ∈ GV k (1 + r') := ea_gv_mul (ea_gv_mul hκinv hh) hwc
  have hge : g *ᵥ e0 k r' = (c * D) • es0 k r' := by
    calc g *ᵥ e0 k r' = κ⁻¹ *ᵥ (c • ((heis0 k r' x)⁻¹ *ᵥ es0 k r')) := by
          rw [hgdef, ← mulVec_mulVec, long_weyl_sends_base_to_dual, ← mulVec_mulVec, mulVec_smul]
      _ = (c * D) • es0 k r' := by
          rw [← hY0', hY0, mulVec_smul κ⁻¹ c, hκκ, smul_smul]
  have hC : herm (Hpk k (1 + r')) (g *ᵥ e0 k r') (e0 k r') = c * D := by
    rw [hge, herm_smul_l, herm_last_first_eq_one, mul_one]
  have hCne : (c * D : ℂ) ≠ 0 := mul_ne_zero hc hDc
  obtain ⟨⟨p1, m, z⟩, ⟨hm, hgp⟩, -⟩ := hOSC k r' g hg (by rw [hC]; exact hCne)
  dsimp only at hm hgp
  rw [hC] at hgp

  have hoe : oneStep k r' p1 (c * D) m z *ᵥ e0 k r' = (c * D) • ((heis0 k r' p1)⁻¹ *ᵥ es0 k r') := by
    rw [oneStep, ← mulVec_mulVec, heisenberg_first_basis hHA, ← mulVec_mulVec, levi_fixes_base_vector, ← mulVec_mulVec, long_weyl_sends_base_to_dual, mulVec_smul]
  have hn1 : (heis0 k r' p1)⁻¹ *ᵥ es0 k r' = es0 k r' := by
    have h' : (c * D) • ((heis0 k r' p1)⁻¹ *ᵥ es0 k r') = (c * D) • es0 k r' := by
      rw [← hoe, ← hgp, hge]
    exact smul_right_injective _ hCne h'
  rw [hHI, heisenberg_last_basis hHA] at hn1
  have hy : p1.1 = 0 := by
    funext j
    have h := congrFun hn1 (mp k r' j)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lift_mp, last_basis_middle_zero, first_basis_middle_zero, mul_zero, add_zero,
      zero_add, Pi.neg_apply, neg_eq_zero] at h
    exact h
  have hb0 : hb k r' (-p1.1) (-p1.2) = 0 := by
    have h := congrFun hn1 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lift_zero_pos, last_basis_zero, first_basis_zero, mul_one,
      zero_add] at h
    exact h
  have hs0 : p1.2 = 0 := by
    have h := congrArg Complex.im hb0
    simpa [hb] using h
  have hp1 : p1 = ((0 : Fin (2 * r' + k + 1) → ℂ), (0 : ℝ)) := Prod.ext hy hs0
  rw [hp1, oneStep, ea_heis0_zero, ea_inv_one, Matrix.one_mul] at hgp
  have hmain : (heis0 k r' x)⁻¹ * w0 k r' c = κ * g := by
    rw [hgdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, UH_mul_inv k (1 + r') hκK.1, Matrix.one_mul]
  refine ⟨κ, hκ, m, hm, z, ?_, ?_⟩
  · rw [hmain, hgp]; simp only [Matrix.mul_assoc]
  · intro l
    have hYs : ∀ b, Yx k r' x (sc r' b) = κ *ᵥ (liftVec k 1 r' (m *ᵥ phiV' k r' b) +
        (-(herm (Hpk k r') (phiV' k r' b) z.1 * (c * D))) • es0 k r') := by
      intro b
      have e1 : Yx k r' x (sc r' b) = ((heis0 k r' x)⁻¹ * w0 k r' c) *ᵥ liftVec k 1 r' (phiV' k r' b) := by
        rw [ea_yx, phiV'_sc, ← mulVec_mulVec, rankOneMatrix_lift, ← mulVec_mulVec, rankOneMatrix_lift]
      have hgl : g *ᵥ liftVec k 1 r' (phiV' k r' b) = liftVec k 1 r' (m *ᵥ phiV' k r' b) +
          (-(herm (Hpk k r') (phiV' k r' b) z.1 * (c * D))) • es0 k r' := by
        rw [hgp, ← mulVec_mulVec, ea_heis_lift hHA, ← mulVec_mulVec, mulVec_sub, lev_lift, mulVec_smul, levi_fixes_base_vector,
          mulVec_sub, rankOneMatrix_lift, mulVec_smul, long_weyl_sends_base_to_dual, smul_smul, sub_eq_add_neg, neg_smul]
      rw [e1, hmain, ← mulVec_mulVec, hgl]
    rw [ea_ga_sc hκK.2 hDpos.ne' (Yx k r' x) (fun a => m *ᵥ phiV' k r' a)
      (fun b => -(herm (Hpk k r') (phiV' k r' b) z.1 * (c * D))) hY0 hYs l, hD2, mul_comm]
end ReciprocityTheory.ChartRestriction.DS.Xi.StepA
