-- Prove2me | solution 1 for GlobalTheory.Cyc.exists_invariant_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:04:44.748993+00:00
-- url     : https://prove2.me/submissions/9c3d047f-6e45-4ab8-a974-414dd18154b4

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_c3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLaws
import Definitions.hex_79.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowSubOneOfNotDvd
import Definitions.hex_b9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddValuationFinExt
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
import Theorems.hex_01.hex_05.Thm_GlobalTheory_Cyc_InvBasis_exists_basis
import Theorems.hex_31.hex_91.Thm_GlobalTheory_Cyc_InvBasis_bound_le
import Theorems.hex_f7.hex_bb.Thm_GlobalTheory_Cyc_InvBasis_tendsto_of_le
import Theorems.hex_79.hex_1b.Thm_GlobalTheory_Cyc_InvBasis_norm_algebraMap
import Theorems.hex_52.hex_b8.Thm_GlobalTheory_Cyc_act_X
import Theorems.hex_98.hex_4a.Thm_GlobalTheory_Cyc_coeff_one_cyc
import Theorems.hex_50.hex_21.Thm_GlobalTheory_Cyc_norm_unit_zpow_sub_one
import Theorems.hex_e7.hex_fa.Thm_GlobalTheory_Per_Val_mem_OL_iff
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.Cyc
open InvBasis
namespace GlobalTheory.Cyc
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], ∀ (LL : FinExt l) (s r : ℕ) (u : ℤ_[l]ˣ), 1 ≤ s → (l = 2 → 2 ≤ s) → ‖(u : ℤ_[l]) - 1‖ = (l : ℝ) ^ (-(s : ℤ)) → ∀ G : Matrix (Fin r) (Fin r) (PowerSeries ↥(OL LL)), G.map PowerSeries.constantCoeff = 1 → ∃ U V : Matrix (Fin r) (Fin r) (PowerSeries ↥LL.1), U * V = 1 ∧ U.map PowerSeries.constantCoeff = 1 ∧ G.map (PowerSeries.map (algebraMap ↥(OL LL) ↥LL.1)) * U.map (act l ↥LL.1 u) = U ∧ (∀ c : Fin r → PowerSeries ↥LL.1, (G.map (PowerSeries.map (algebraMap ↥(OL LL) ↥LL.1))).mulVec (fun i => act l ↥LL.1 u (c i)) = c → c = U.mulVec fun i => PowerSeries.C (PowerSeries.constantCoeff (c i))) ∧ ∀ i j, (∀ r : ℝ, 0 < r → r < (l : ℝ) ^ (-((s : ℝ) + 1 / ((l : ℝ) - 1))) → Filter.Tendsto (fun k : ℕ => ‖((PowerSeries.coeff k (U i j) : ↥LL.1) : Om l)‖ * r ^ k) Filter.atTop (nhds 0)) ∧ (∀ r : ℝ, 0 < r → r < (l : ℝ) ^ (-((s : ℝ) + 1 / ((l : ℝ) - 1))) → Filter.Tendsto (fun k : ℕ => ‖((PowerSeries.coeff k (V i j) : ↥LL.1) : Om l)‖ * r ^ k) Filter.atTop (nhds 0)) := by
  intro l hl LL s r u hs h2 hu G hG
  have h1 : (1 : ℝ) < l := by exact_mod_cast hl.out.one_lt
  have hnorm : ∀ n : ℕ, n ≠ 0 → ‖1 - coeff 1 (act l ↥LL.1 u X) ^ n‖ =
      (l : ℝ) ^ (-(s : ℤ)) * ‖(n : ℤ_[l])‖ := fun n hn => by
    have h := norm_unit_zpow_sub_one l s u hs h2 hu n (by exact_mod_cast hn)
    rw [zpow_natCast, Units.val_pow_eq_pow_val, Int.cast_natCast] at h
    rw [act_X, coeff_one_cyc, ← h, norm_sub_rev, ← norm_algebraMap l LL, map_sub, map_pow, map_one]
  have hpos : ∀ n : ℕ, n ≠ 0 → 0 < ‖(n : ℤ_[l])‖ := fun n hn => norm_pos_iff.2 (by exact_mod_cast hn)
  have hstep : ∀ n : ℕ, (l : ℝ) ^ (n * s) * ‖(n.factorial : ℤ_[l])‖⁻¹ =
      (l : ℝ) ^ (-(s : ℤ)) * ‖((n + 1 : ℕ) : ℤ_[l])‖ *
        ((l : ℝ) ^ ((n + 1) * s) * ‖((n + 1).factorial : ℤ_[l])‖⁻¹) := fun n => by
    have := hpos (n + 1) n.succ_ne_zero
    have := hpos _ n.factorial_ne_zero
    rw [Nat.factorial_succ, Nat.cast_mul, norm_mul, zpow_neg, zpow_natCast]
    field_simp
    ring
  obtain ⟨U, V, hUV, hU0, hGU, huniq, hbd⟩ := exists_basis (act l ↥LL.1 u)
    (algebraMap ↥(OL LL) ↥LL.1) (fun x => (GlobalTheory.Per.Val.mem_OL_iff LL x.1).1 x.2) (cyc l ↥(OL LL) u)
    (by
      rw [act_X, cyc, cyc, map_sub, map_one]
      congr 1)
    (by rw [act_X, cyc_const])
    (fun n => (l : ℝ) ^ (n * s) * ‖(n.factorial : ℤ_[l])‖⁻¹) (by simp)
    (monotone_nat_of_le_succ fun n => by
      have hf := hpos _ (n + 1).factorial_ne_zero
      refine (hstep n).le.trans (mul_le_of_le_one_left (by positivity) ?_)
      exact mul_le_one₀ (zpow_le_one_of_nonpos₀ h1.le (by omega)) (norm_nonneg _) (PadicInt.norm_le_one _))
    (fun n hn h => by
      have h3 := hnorm n hn
      have := hpos n hn
      rw [h, sub_self, norm_zero] at h3
      exact absurd h3 (by positivity))
    (fun n => by rw [hnorm _ n.succ_ne_zero]; exact (hstep n).le) G hG
  refine ⟨U, V, hUV, hU0, hGU, huniq, fun i j => ⟨fun ρ h0 hρ => ?_, fun ρ h0 hρ => ?_⟩⟩
  · rw [Real.rpow_neg (by positivity)] at hρ
    exact tendsto_of_le _ (fun _ => norm_nonneg _) _ (by positivity)
      (fun n => (hbd i j n).1.trans (bound_le l s n)) ρ h0 hρ
  · rw [Real.rpow_neg (by positivity)] at hρ
    exact tendsto_of_le _ (fun _ => norm_nonneg _) _ (by positivity)
      (fun n => (hbd i j n).2.trans (bound_le l s n)) ρ h0 hρ
end GlobalTheory.Cyc
