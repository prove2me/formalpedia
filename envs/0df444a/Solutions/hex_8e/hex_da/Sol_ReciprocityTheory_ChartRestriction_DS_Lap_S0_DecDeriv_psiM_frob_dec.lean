-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecDeriv.psiM_frob_dec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:30:43.802161+00:00
-- url     : https://prove2.me/submissions/e67ad5f1-637f-4a59-9be5-a45eed33b742

import Definitions.hex_7d.hex_d0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_IfaceSt
import Definitions.hex_68.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PhiDecayCore
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Definitions.hex_fb.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrableOfDecayVG
import Definitions.hex_33.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_DecDerivA
import Definitions.hex_8a.hex_7d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_DecRepro
import Definitions.hex_df.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PsiFunct
import Definitions.hex_b4.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_DecDeriv
import Theorems.hex_4c.hex_eb.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecDeriv_frob_kexp_le
import Theorems.hex_8f.hex_a8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecDeriv_one_le_frob
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_23.hex_64.Thm_ReciprocityTheory_ChartRestriction_DS_S7_hs_nonnegVG
import Theorems.hex_78.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_S7_polar_exists
import Theorems.hex_71.hex_7d.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_dec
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
open MeasureTheory Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecDeriv
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecDeriv
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) (lam : Fin n → ℝ) (h : ℝ) (T : S7.KType ε (lowK ε lam))
    (μ : Fin n → ℤ) (hlam : S7.IsHCParam lam) (hgap : GapAtLeast ε lam h) (hh : 0 < h)
    (hq : 1 ≤ S7.q0 ε) (hμ : S7.IsMu lam μ) :
    ∃ C : ℝ, ∀ g ∈ UJset ε,
      ‖S7.PsiM T μ g‖ ≤ C * frob g ^ (-(h / (8 * Real.sqrt (2 * (S7.q0 ε : ℝ))))) := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exfalso; simp [S7.q0, pOf] at hq
    · exact hn
  set r := Real.sqrt (2 * (S7.q0 ε : ℝ)) with hr
  set a := h / (8 * r) with ha
  have hq1 : (1 : ℝ) ≤ S7.q0 ε := by exact_mod_cast hq
  have hr1 : 1 ≤ r := by rw [hr, Real.one_le_sqrt]; linarith
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  refine ⟨Real.exp a * Real.sqrt n ^ a, fun g hg => ?_⟩
  obtain ⟨k, X, hX, rfl⟩ := S7.polar_exists hg
  have hb := S7.psiM_dec T μ hμ hlam hgap hq k hX
  set s := Real.sqrt (S7.hs X) with hsdef
  have hs0 : 0 ≤ S7.hs X := S7.hs_nonnegVG X
  have hs0' : 0 ≤ s := Real.sqrt_nonneg _
  have hss : S7.hs X = s ^ 2 := (Real.sq_sqrt hs0).symm
  set m := min (S7.hs X) (s / r) with hm
  have hkey : a * s - a ≤ (h / 8) * m := by
    have has : a * s = (h / 8) * (s / r) := by rw [ha]; field_simp
    by_cases hc : 1 ≤ s * r
    · have hle : s / r ≤ S7.hs X := by
        rw [hss, div_le_iff₀ (by linarith)]; nlinarith
      rw [hm, min_eq_right hle, ← has]; linarith
    · push_neg at hc
      have hs1 : s < 1 := by nlinarith
      have hm0 : 0 ≤ m := le_min hs0 (div_nonneg hs0' (by linarith))
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ h / 8) hm0]
  have hF := frob_kexp_le ε k X hX
  have hF1 := one_le_frob hn ε _ hg
  have h1 : (Real.sqrt n * Real.exp s) ^ (-a) ≤ frob (S7.toMK k * NormedSpace.exp X) ^ (-a) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hF (by linarith)
  have h2 : (Real.sqrt n * Real.exp s) ^ (-a) = (Real.sqrt n ^ a)⁻¹ * Real.exp (-(a * s)) := by
    rw [Real.mul_rpow hsn.le (Real.exp_pos _).le, ← Real.exp_mul, Real.rpow_neg hsn.le]
    congr 2; ring
  have hpa : 0 < Real.sqrt n ^ a := Real.rpow_pos_of_pos hsn a
  have hm' : -(h / 8) * m = -((h / 8) * m) := by ring
  calc ‖S7.PsiM T μ (S7.toMK k * NormedSpace.exp X)‖ ≤ Real.exp (-(h / 8) * m) := hb
    _ ≤ Real.exp (a - a * s) := Real.exp_le_exp.2 (by rw [hm']; linarith)
    _ = Real.exp a * Real.sqrt n ^ a * ((Real.sqrt n ^ a)⁻¹ * Real.exp (-(a * s))) := by
        rw [sub_eq_add_neg, Real.exp_add]; field_simp
    _ ≤ Real.exp a * Real.sqrt n ^ a * frob (S7.toMK k * NormedSpace.exp X) ^ (-a) := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecDeriv
