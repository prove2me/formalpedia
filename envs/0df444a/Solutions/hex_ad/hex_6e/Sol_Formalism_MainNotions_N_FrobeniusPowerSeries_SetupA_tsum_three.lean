-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA.tsum_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:25:33.327112+00:00
-- url     : https://prove2.me/submissions/6bf35582-482c-4532-ae11-bd455e99bd83

import Definitions.hex_29.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmBoundsBOfAdm
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_7c.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InvSubOneSqLeInv
import Definitions.hex_e3.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LenTLeThree
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA
theorem _root_.solution (l : ℕ) (hl : 11 ≤ l) (f : ℕ → ℝ) (x₀ x₁ X : ℝ) (hf : ∀ a, 0 ≤ f a)
    (h0 : f 0 ≤ x₀) (h1 : f 1 ≤ x₁) (h2 : ∀ a, 2 ≤ a → f a ≤ X) :
    ∑' a : ℕ, f a * ((l : ℝ) - 1) ^ (-(a : ℤ)) ≤
      x₀ + x₁ / ((l : ℝ) - 1) + X / (((l : ℝ) - 1) * ((l : ℝ) - 2)) := by
  have ht : (11:ℝ) ≤ (l:ℝ) := by exact_mod_cast hl
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((l:ℝ) - 1)⁻¹ := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; exact inv_nonneg.mpr (by linarith)
  have hqm : q * ((l:ℝ) - 1) = 1 := by rw [hq]; exact inv_mul_cancel₀ (by linarith)
  have hq1 : q < 1 := by nlinarith
  have hterm : ∀ a : ℕ, ((l:ℝ) - 1) ^ (-(a:ℤ)) = q ^ a := by
    intro a; rw [hq, inv_pow, zpow_neg, zpow_natCast]
  simp_rw [hterm]
  have hX : 0 ≤ X := le_trans (hf 2) (h2 2 le_rfl)
  have hB : ∀ a, f a ≤ max (f 0) (max (f 1) X) := by
    intro a
    rcases a with _ | _ | a
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (h2 _ (by omega)) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hsum : Summable (fun a : ℕ => f a * q ^ a) :=
    Summable.of_nonneg_of_le (fun a => mul_nonneg (hf a) (pow_nonneg hq0 a))
      (fun a => mul_le_mul_of_nonneg_right (hB a) (pow_nonneg hq0 a))
      ((summable_geometric_of_lt_one hq0 hq1).mul_left _)
  have hsplit := Summable.sum_add_tsum_nat_add 2 hsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    mul_one] at hsplit
  have htail : ∑' i : ℕ, f (i + 2) * q ^ (i + 2) ≤ X * q ^ 2 * (1 - q)⁻¹ := by
    have hs2 : Summable (fun i : ℕ => X * q ^ 2 * q ^ i) :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left _
    have hs1 : Summable (fun i : ℕ => f (i + 2) * q ^ (i + 2)) :=
      (summable_nat_add_iff 2).mpr hsum
    calc ∑' i : ℕ, f (i + 2) * q ^ (i + 2) ≤ ∑' i : ℕ, X * q ^ 2 * q ^ i := by
          refine Summable.tsum_le_tsum (fun i => ?_) hs1 hs2
          calc f (i + 2) * q ^ (i + 2) ≤ X * q ^ (i + 2) :=
                mul_le_mul_of_nonneg_right (h2 _ (by omega)) (pow_nonneg hq0 _)
            _ = X * q ^ 2 * q ^ i := by ring
      _ = X * q ^ 2 * (1 - q)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  have e1 : x₁ / ((l:ℝ) - 1) = x₁ * q := by rw [hq, div_eq_mul_inv]
  have e2 : X * q ^ 2 * (1 - q)⁻¹ = X / (((l:ℝ) - 1) * ((l:ℝ) - 2)) := by
    have h1' : (l:ℝ) - 1 ≠ 0 := by linarith
    have h2' : (l:ℝ) - 2 ≠ 0 := by linarith
    have h3' : (l:ℝ) - 1 - 1 ≠ 0 := by linarith
    rw [hq]; field_simp; ring
  have hx1 : f 1 * q ≤ x₁ * q := mul_le_mul_of_nonneg_right h1 hq0
  rw [e1, ← e2, ← hsplit]
  linarith
end Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA
